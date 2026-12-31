// OEIS A060427. For every prime p in [lo, hi), return the maximum
// multiplicity of a residue among 1!,..., (p-1)! when >= report.
// Ties go to the smallest residue. No probabilistic filters.
// Adapted from the supplied Problem1056 AVX-512 program. Linux, GCC, OpenMP.
#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <math.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#if !defined(PORTABLE) && defined(__AVX512F__) && defined(__AVX512BW__) && defined(__AVX512DQ__) && defined(__AVX2__) && defined(__FMA__)
#define VECTORS 1
#include <immintrin.h>
#endif
#if defined(VECTORS) && defined(__AVX512IFMA__) && !defined(NO_IFMA)
#define IFMA 1
#define BACKEND "AVX-512 IFMA"
#elif defined(VECTORS)
#ifdef __FAST_MATH__
#error "FMA backend requires normal floating-point semantics"
#endif
#define BACKEND "AVX-512 FMA"
#elif !defined(PORTABLE) && defined(__AVX2__)
#include <immintrin.h>
#define USE_AVX2 1
#define BACKEND "AVX2"
#else
#define BACKEND "portable integer"
#endif

#define LIMIT (1u<<30)
#define SHIFT 16
#define WIDTH (1u<<SHIFT)
#define HALF (WIDTH/2)
#ifndef CAP
#define CAP (HALF/2+2048u)
#endif
#ifndef NV
#ifdef IFMA
#define NV 6
#else
#define NV 8
#endif
#endif
#define S (8*NV)
#ifndef WC
#define WC 64
#endif

_Static_assert(NV >= 1 && NV <= 16, "NV must be 1..16");
_Static_assert(WC>=32 && WC<=256 && (WC&(WC-1))==0,"WC must be 32,64,128 or 256");
_Static_assert(CAP>=HALF/2 && CAP%32==0,"Need enough aligned storage for packed counts");

static void fail(const char *msg) {
    fprintf(stderr,"Fatal: %s\n",msg);
    exit(2);
}
static void *alloc_space(size_t bytes) {
    void *p=NULL;
    if(posix_memalign(&p,4096,bytes?bytes:4096)) fail("out of memory");
#ifdef MADV_HUGEPAGE
    if(bytes>=2097152) madvise(p,bytes,MADV_HUGEPAGE);
#endif
    return p;
}
typedef struct { uint32_t count, value; } Result;
static Result scalar(uint32_t p) {
    uint32_t *cnt=calloc(p,sizeof(*cnt));
    if(!cnt) fail("scalar allocation");
    Result best={0,0};
    uint64_t f=1;
    for(uint32_t m=1;m<p;++m) {
        f=f*m%p;
        uint32_t c=++cnt[f];
        if(c>best.count || (c==best.count && f<best.value)) best=(Result){c,(uint32_t)f};
    }
    if(f!=p-1) fail("scalar Wilson check");
    free(cnt);
    return best;
}
// Each bucket counts 32768 residues. Store the parity of the index in bit 0.
// After counting, reuse the front of the bucket for packed even/odd counts.
typedef struct {
    uint16_t *buf, *staging;
    uint32_t *pos,*len;
    uint8_t *cnt;
    uint32_t parts, *candidates, nc, maxc;
    int overflow;
} Workspace;
// Omit both sign and parity while ruling primes out. A rare surviving
// prime is passed back to the exact, parity-aware path with the same RAM.
#ifndef BLOCK
#define BLOCK 256u
#endif
#ifndef MIN_FOLD
#define MIN_FOLD 17u
#endif
#define BUCKET 69632u
_Static_assert(BLOCK>=32 && BLOCK<=1024 && (BLOCK&(BLOCK-1))==0,
               "BLOCK must be a power of two from 32 to 1024");
_Static_assert(BUCKET % BLOCK == 0, "whole blocks required");
_Static_assert(MIN_FOLD >= 2, "minimum threshold must be at least two");
static inline uint32_t folded(uint32_t x,uint32_t p) {
    return x<p-x ? x : p-x;
}
#if defined(VECTORS) || defined(USE_AVX2)
// The two halfwords are already in the vector. Passing them separately
// lets the compiler extract the bucket directly and store the low half.
// Only a full staging block needs the bucket number a second time.
static inline __attribute__((always_inline))
void put_one(uint32_t j, uint16_t val, uint32_t *restrict cursor,uint32_t *restrict len,
                uint16_t *restrict stage,uint16_t *restrict buf) {
    uint32_t off=++cursor[j];
    stage[off-1]=val;
    if(__builtin_expect((off&(BLOCK-1))==0,0)) {
        cursor[j]=off-BLOCK;
        j=(off-1)/BLOCK;
        const uint32_t t=len[j];
        if(t>=BUCKET){len[j]=BUCKET+1;return;}
        len[j]=t+BLOCK;
        uint16_t *dst=buf+(size_t)j*BUCKET+t;
        const uint16_t *src=stage+(off-BLOCK);
#ifdef VECTORS
        for(unsigned i=0;i<BLOCK;i+=32)
            _mm512_stream_si512((__m512i*)(dst+i),_mm512_load_si512(src+i));
#else
        for(unsigned i=0;i<BLOCK;i+=16)
            _mm256_stream_si256((__m256i*)(dst+i),_mm256_load_si256((const __m256i*)(src+i)));
#endif
    }
}
#endif
static inline __attribute__((always_inline))
void put_folded(uint32_t x,uint32_t *restrict cursor,uint32_t *restrict len,
                uint16_t *restrict stage,uint16_t *restrict buf) {
    const uint32_t j=x>>16;
    const uint32_t k=cursor[j]++;
    stage[k]=(uint16_t)x;
    if(__builtin_expect((k&(BLOCK-1))==BLOCK-1,0)) {
        cursor[j]=k+1-BLOCK;
        const uint32_t t=len[j];
        if(t>=BUCKET){len[j]=BUCKET+1;return;}
        len[j]=t+BLOCK;
        uint16_t *dst=buf+(size_t)j*BUCKET+t;
        const uint16_t *src=stage+(k+1-BLOCK);
#ifdef VECTORS
        for(unsigned i=0;i<BLOCK;i+=32)
            _mm512_stream_si512((__m512i*)(dst+i),_mm512_load_si512(src+i));
#else
        memcpy(dst,src,BLOCK*2);
#endif
    }
}

static Workspace setup(uint32_t high) {
    Workspace w={0};
    size_t parts=(high>>15)+1;
    size_t groups=(high>>17)+1;
    size_t bufsize=parts*CAP, compact=groups*BUCKET;
    w.buf=alloc_space((bufsize>compact?bufsize:compact)*sizeof(uint16_t));
    w.len=alloc_space(groups*4);
    w.pos=alloc_space(parts*4);
    w.cnt=alloc_space(WIDTH);
    w.maxc=high/4096+128;
    w.candidates=alloc_space((size_t)w.maxc*4);
    w.staging=alloc_space((parts*WC>groups*BLOCK?parts*WC:groups*BLOCK)*2);
    return w;
}
static void release(Workspace w) {
    free(w.buf); free(w.pos); free(w.len); free(w.cnt); free(w.staging); free(w.candidates);
}
static inline __attribute__((always_inline)) void put(Workspace *w,uint32_t code) {
    uint32_t part=code>>16;
    uint32_t k=w->pos[part]++;
    uint16_t *q=w->staging+part*WC;
    q[k&(WC-1)]=(uint16_t)code;
    if((k&(WC-1))==WC-1) {
        if(__builtin_expect(k>=CAP,0)) { w->overflow=1; return; }
        uint16_t *dst=w->buf+(size_t)part*CAP+(k+1-WC);
#ifdef VECTORS
        for(int i=0;i<WC;i+=32)
            _mm512_stream_si512((__m512i *)(dst+i),_mm512_load_si512(q+i));
#else
        memcpy(dst,q,WC*2);
#endif
    }
}
static void flush(Workspace *w) {
#if defined(VECTORS) || defined(USE_AVX2)
    _mm_sfence();
#endif
    for(uint32_t j=0;j<w->parts;j++){
        uint32_t n=w->pos[j];
        if(n>CAP) {w->overflow=1;continue;}
        memcpy(w->buf+(size_t)j*CAP+(n&~(WC-1)),w->staging+j*WC,(n&(WC-1))*2);
    }
}
static int pack(Workspace *w, uint32_t h, uint32_t report) {
    // At 13..15, H < report-8 and both reflected parity counts <5
    // imply a total below report. The residue p-1 is always tested.
    // At report >=16, collect only H>=report-10 or either parity >=6.
    // Cap threshold at 8. Overflow of the list requests the full scan.
    w->nc=0;
    unsigned cut=report>=18?8:report>=16?report-10:report>=13?report-8:5;
    unsigned parityCut=report>=16?6:5;
    uint8_t *cnt=w->cnt;
    uint64_t seen=0;
    for(uint32_t j=0;j<w->parts;++j) {
        uint16_t *q=w->buf+(size_t)j*CAP;
        uint32_t n=w->pos[j];
        memset(cnt,0,WIDTH);
        for(uint32_t i=0;i<n;++i) cnt[q[i]]++;
        // A byte wrap loses 256 from the sum and therefore triggers a full
        // scalar recount. Counts over 15 cannot be packed and also trigger it.
#ifdef VECTORS
        __m512i mx=_mm512_setzero_si512(),sum=mx;
        uint8_t *out=(uint8_t*)q;
        for(uint32_t i=0;i<WIDTH;i+=64){
            __m512i v=_mm512_load_si512(cnt+i);
            mx=_mm512_max_epu8(mx,v);
            sum=_mm512_add_epi64(sum,_mm512_sad_epu8(v,_mm512_setzero_si512()));
            if(report>=13 && w->nc<w->maxc) {
                __m512i totals=_mm512_maddubs_epi16(v,_mm512_set1_epi16(0x101));
                __m512i hi=_mm512_max_epu8(v,_mm512_srli_epi16(v,8));
                uint32_t bits=_mm512_cmpge_epu16_mask(totals,_mm512_set1_epi16(cut)) |
                    _mm512_cmpge_epu16_mask(_mm512_and_si512(hi,_mm512_set1_epi16(255)),_mm512_set1_epi16(parityCut));
                while(bits && w->nc<w->maxc){
                    w->candidates[w->nc++]=j*HALF+i/2+__builtin_ctz(bits);
                    bits&=bits-1;
                }
            }
            __m512i pairs=_mm512_maddubs_epi16(v,_mm512_set1_epi16(0x1001));
            _mm256_store_si256((__m256i*)(out+i/2),_mm512_cvtepi16_epi8(pairs));
        }
        if(_mm512_cmpgt_epu8_mask(mx,_mm512_set1_epi8(15)))return 0;
        seen+=_mm512_reduce_add_epi64(sum);
#else
        uint8_t *out=(uint8_t*)q;
        for(uint32_t i=0;i<HALF;i++) {
            unsigned e=cnt[2*i],o=cnt[2*i+1];
            if((e|o)>15)return 0;
            if(report>=13 && (e+o>=cut || e>=parityCut || o>=parityCut) && w->nc<w->maxc)
                w->candidates[w->nc++]=j*HALF+i;
            out[i]=e|(o<<4);
            seen+=e+o;
        }
#endif
    }
    return seen==h;
}
static inline uint32_t inverse(uint32_t a, uint32_t p) {
    int64_t t=0, nt=1;
    uint32_t r=p,nr=a;
    while(nr){
        uint32_t q=r/nr, tmp=r-q*nr;
        r=nr; nr=tmp;
        int64_t u=t-q*nt; t=nt; nt=u;
    }
    if(r!=1)fail("inverse failed");
    return (uint32_t)(t<0?t+p:t);
}
static inline unsigned folded_count(const Workspace *w,uint32_t x) {
    return ((uint8_t*)(w->buf+(size_t)(x>>16)*BUCKET))[x&65535];
}
// H(x) counts the first half, identifying x with -x. Write |r|_p=min(r,p-r).
// Wilson gives an upper bound H(|r|_p)+H(|1/r|_p)+[r=-1] for the full count.
// We deliberately overcount the midpoint. For the exceptional class check
// 2H(1)+1 separately. For any other class one of the two bins must reach
// ceil(target/2), and the partner operation is an involution even at fixed
// points. Return false only on a proved exclusion. Every overflow falls back.
static int may_match(Workspace *w,uint32_t p,unsigned target) {
    const unsigned cut=(target+1)/2;
    uint8_t *cnt=w->cnt;
    uint64_t seen=0;
    w->nc=0;
#if defined(VECTORS) || defined(USE_AVX2)
    _mm_sfence();
#endif
    for(uint32_t j=0;j<w->parts;++j) {
        uint16_t *q=w->buf+(size_t)j*BUCKET;
        uint32_t n=w->len[j],tail=w->pos[j]-j*BLOCK;
        if(n+tail>BUCKET)return 1;
        memcpy(q+n,w->staging+j*BLOCK,tail*2);
        n+=tail;
        memset(cnt,0,WIDTH);
        #pragma GCC unroll 4
        for(uint32_t i=0;i<n;++i)cnt[q[i]]++;
#ifdef VECTORS
        __m512i sum=_mm512_setzero_si512();
        for(uint32_t i=0;i<WIDTH;i+=64){
            __m512i v=_mm512_load_si512(cnt+i);
            sum=_mm512_add_epi64(sum,_mm512_sad_epu8(v,_mm512_setzero_si512()));
            uint64_t mask=_mm512_cmpge_epu8_mask(v,_mm512_set1_epi8(cut));
            while(mask){
                if(w->nc>=w->maxc)return 1;
                w->candidates[w->nc++]=j*WIDTH+i+__builtin_ctzll(mask);
                mask&=mask-1;
            }
            _mm512_store_si512((uint8_t*)q+i,v);
        }
        seen+=_mm512_reduce_add_epi64(sum);
#elif defined(USE_AVX2)
        __m256i sum=_mm256_setzero_si256();
        for(uint32_t i=0;i<WIDTH;i+=32){
            __m256i v=_mm256_load_si256((__m256i*)(cnt+i));
            sum=_mm256_add_epi64(sum,_mm256_sad_epu8(v,_mm256_setzero_si256()));
            __m256i limit=_mm256_set1_epi8(cut);
            uint32_t mask=_mm256_movemask_epi8(_mm256_cmpeq_epi8(_mm256_min_epu8(v,limit),limit));
            while(mask){
                if(w->nc>=w->maxc)return 1;
                w->candidates[w->nc++]=j*WIDTH+i+__builtin_ctz(mask);
                mask&=mask-1;
            }
            _mm256_store_si256((__m256i*)((uint8_t*)q+i),v);
        }
        seen+=_mm256_extract_epi64(sum,0)+_mm256_extract_epi64(sum,1)
             +_mm256_extract_epi64(sum,2)+_mm256_extract_epi64(sum,3);
#else
        for(uint32_t i=0;i<WIDTH;i++){
            if(cnt[i]>=cut){
                if(w->nc>=w->maxc)return 1;
                w->candidates[w->nc++]=j*WIDTH+i;
            }
            seen+=cnt[i];
        }
        memcpy(q,cnt,WIDTH);
#endif
    }
    // A wrapping byte loses a multiple of 256 from this sum.
    if(seen!=(p-1)/2 || 2*folded_count(w,1)+1>=target)return 1;
    for(uint32_t i=0;i<w->nc;i++){
        uint32_t x=w->candidates[i];
        if(!x||x>(p-1)/2)fail("invalid folded residue");
        uint32_t y=folded(inverse(x,p),p);
        if(folded_count(w,x)+folded_count(w,y)>=target)return 1;
    }
    return 0;
}

static inline unsigned get(const Workspace *w, uint32_t r) {
    return ((const uint8_t*)(w->buf+(size_t)(r>>15)*CAP))[r&(HALF-1)];
}
// Wilson: m! * (p-1-m)! = (-1)^(m+1). The midpoint contributes twice
// to the expression, while (p-1)! is absent. Correct both explicitly.
static inline void consider(const Workspace *w, uint32_t p, uint32_t mid,
                            uint32_t r, uint32_t inv, Result *best) {
    unsigned v=get(w,r);
    unsigned n=(v&15)+(v>>4)+(get(w,inv)>>4)+(get(w,p-inv)&15)+(r==p-1)-(r==mid);
    if(n>best->count || (n==best->count && r<best->value)) *best=(Result){n,r};
}
static Result search(const Workspace *w, uint32_t p, uint32_t mid, uint32_t report) {
    Result best={0,0};
    consider(w,p,mid,p-1,p-1,&best);
    if(report>=13 && w->nc<w->maxc){
        for(uint32_t k=0;k<w->nc;k++){
            uint32_t r=w->candidates[k];
            if(!r || r>=p)fail("bad candidate");
            uint32_t iv=inverse(r,p);
            consider(w,p,mid,r,iv,&best);
            consider(w,p,mid,iv,r,&best);
            consider(w,p,mid,p-iv,p-r,&best);
        }
        return best;
    }
    // If all three contributing bins have total < t then c(r) <= 3*(t-1)
    // for every r except p-1. Scan additional levels only for low report values.
    unsigned t=(report+2)/3;
    if(t>7)t=7;
    if(t<4)t=4;
    for(;;--t) {
        for(uint32_t j=0;j<w->parts;j++) {
            const uint8_t *a=(const uint8_t*)(w->buf+(size_t)j*CAP);
            for(uint32_t k=0;k<HALF;k+=64) {
#ifdef VECTORS
                __m512i v=_mm512_load_si512(a+k),mask=_mm512_set1_epi8(15);
                __m512i tot=_mm512_add_epi8(_mm512_and_si512(v,mask),
                                        _mm512_and_si512(_mm512_srli_epi16(v,4),mask));
                uint64_t bits=_mm512_cmpge_epu8_mask(tot,_mm512_set1_epi8(t));
#else
                uint64_t bits=0;
                for(int l=0;l<64;l++){
                    unsigned x=a[k+l];
                    if((x>>4)+(x&15)>=t) bits |= UINT64_C(1)<<l;
                }
#endif
                while(bits) {
                    unsigned b=__builtin_ctzll(bits);
                    bits&=bits-1;
                    uint32_t r=j*HALF+k+b;
                    if(!r || r>=p)fail("bad residue");
                    uint32_t iv=inverse(r,p);
                    consider(w,p,mid,r,iv,&best);
                    consider(w,p,mid,iv,r,&best);
                    consider(w,p,mid,p-iv,p-r,&best);
                }
            }
        }
        if(report>3*(t-1) || best.count>3*(t-1))return best;
    }
}
#ifdef IFMA
// R = 2^52. Factor m is (actual index)*R mod p, plus multiples of p.
// IFMA multiplies low 52 bits only. m < 2^51, v < 2p. With
// u = (v*m)*p^(-1) mod R, the low halves of v*m and u*p are identical.
// v' = p + high(v*m) - high(u*p) is in (0,2p) and congruent to v*index.
static inline __attribute__((always_inline)) __m512i mm52(__m512i v,__m512i m,__m512i P,__m512i pinv) {
    __m512i z=_mm512_setzero_si512();
    __m512i lo=_mm512_madd52lo_epu64(z,v,m);
    __m512i hi=_mm512_madd52hi_epu64(P,v,m);
    __m512i u=_mm512_madd52lo_epu64(z,lo,pinv);
    return _mm512_sub_epi64(hi,_mm512_madd52hi_epu64(z,u,P));
}
static inline __attribute__((always_inline)) __m256i to_int(__m512i x,__m512i P) {
    return _mm512_cvtepi64_epi32(_mm512_min_epu64(x,_mm512_sub_epi64(x,P)));
}
// The IFMA representation lies in (0,2p). First take its absolute
// distance to p, then fold the sign, without a scalar remainder.
static inline __m256i fold_ifma(__m512i x,__m512i P) {
    __m512i z=_mm512_abs_epi64(_mm512_sub_epi64(x,P));
    return _mm512_cvtepi64_epi32(_mm512_min_epu64(z,_mm512_sub_epi64(P,z)));
}
static inline __attribute__((always_inline))
uint32_t generate(Workspace *w,uint32_t p,int fold) {
    uint32_t *restrict cursor=w->pos, *restrict len=w->len;
    uint16_t *restrict stage=w->staging,*restrict buf=w->buf;
    uint32_t h=(p-1)/2, L=(h/S)&~1u;
    uint32_t u[S] __attribute__((aligned(64))), starts[S], ends[S];
    uint64_t pi=1,rho=(1ULL<<52)%p;
    for(int k=0;k<6;k++) pi*=2-(uint64_t)p*pi;
    __m512i P=_mm512_set1_epi64(p),inv=_mm512_set1_epi64(pi&((1ULL<<52)-1)),one=_mm512_set1_epi64(rho);
    __m512i m[NV],v[NV];
    for(int j=0;j<NV;j++) v[j]=_mm512_set1_epi64(1);
    const uint32_t chunk=1u<<20;
    // First pass only: consume two indices per multiply. The encoded
    // pair polynomial F(x)=x*(x+1)*R has differences (4*x+6)*R and
    // 8*R for step 2. Rebase every 1024 pairs so m remains below 2^50.
    __m512i diff[NV], dd=_mm512_set1_epi64((8*rho)%p);
    uint32_t du[S] __attribute__((aligned(64)));
    for(uint32_t t0=0;t0<L;t0+=2048){
        for(uint32_t i=0;i<S;i++){
            uint64_t x=1+i*L+t0;
            u[i]=((x*(x+1)%p)*rho)%p;
            du[i]=((4*x+6)*rho)%p;
        }
        for(int j=0;j<NV;j++){
            m[j]=_mm512_cvtepu32_epi64(_mm256_load_si256((__m256i*)(u+8*j)));
            diff[j]=_mm512_cvtepu32_epi64(_mm256_load_si256((__m256i*)(du+8*j)));
        }
        uint32_t last=L-t0<2048?L:t0+2048;
        for(uint32_t t=t0;t<last;t+=2)
            for(int j=0;j<NV;j++){
                v[j]=mm52(v[j],m[j],P,inv);
                m[j]=_mm512_add_epi64(m[j],diff[j]);
                diff[j]=_mm512_add_epi64(diff[j],dd);
            }
    }
    uint32_t prod[S] __attribute__((aligned(64)));
    for(int j=0;j<NV;j++) _mm256_store_si256((__m256i*)(prod+8*j),to_int(v[j],P));
    uint64_t acc=1;
    for(int i=0;i<S;i++) {
        starts[i]=acc;
        acc=acc*prod[i]%p;
        ends[i]=acc;
    }
    for(uint32_t i=S*L+1;i<=h;i++){
        acc=acc*i%p;
        if(fold)put_folded(folded(acc,p),cursor,len,stage,buf);
        else put(w,(acc<<1)|(i&1));
    }
    if(acc*acc%p!=((h&1)?1:p-1)) fail("Wilson midpoint check failed");
    for(int j=0;j<NV;j++) v[j]=_mm512_cvtepu32_epi64(_mm256_loadu_si256((__m256i*)(starts+8*j)));
    for(uint32_t t0=0;t0<L;t0+=chunk){
        for(uint32_t i=0;i<S;i++) u[i]=((1+i*L+t0)*rho)%p;
        for(int j=0;j<NV;j++)m[j]=_mm512_cvtepu32_epi64(_mm256_load_si256((__m256i*)(u+8*j)));
        uint32_t last=L-t0<chunk?L:t0+chunk;
        for(uint32_t t=t0;t<last;t++){
            for(int j=0;j<NV;j++) {
                v[j]=mm52(v[j],m[j],P,inv);
                m[j]=_mm512_add_epi64(m[j],one);
                _mm256_store_si256((__m256i*)(u+8*j),fold?fold_ifma(v[j],P):to_int(v[j],P));
            }
            if(fold) {
                // AVX-512 on x86 is little-endian.
                typedef uint16_t __attribute__((may_alias)) halfword;
                const halfword *z=(const halfword*)u;
                #pragma GCC unroll 128
                for(unsigned j=0;j<S;j++){
                    put_one(z[j*2+1],z[j*2],cursor,len,stage,buf);
                }
            }else{
                unsigned parity=1-(t&1);
                #pragma GCC unroll 8
                for(unsigned j=0;j<S;j++)put(w,(u[j]<<1)|parity);
            }
        }
    }
    for(int j=0;j<S;j++) if(u[j]!=(fold?folded(ends[j],p):ends[j]))fail("segment endpoint check failed");
    return (uint32_t)acc;
}
#elif defined(VECTORS)
// Round the estimated quotient to nearest. The resulting integer is a signed
// representative in (-p,p); normalize only when storing a residue.
static inline __attribute__((always_inline)) __m512d mul_fp(__m512d v,__m512d m,__m512d P,__m512d inv) {
    __m512d hi=_mm512_mul_pd(v,m);
    __m512d lo=_mm512_fmsub_pd(v,m,hi);
    __m512d q=_mm512_roundscale_pd(_mm512_mul_pd(hi,inv),_MM_FROUND_TO_NEAREST_INT|_MM_FROUND_NO_EXC);
    return _mm512_add_pd(_mm512_fnmadd_pd(q,P,hi),lo);
}
static inline __attribute__((always_inline)) __m256i to_int(__m512d x,uint32_t p) {
    __m256i v=_mm512_cvttpd_epi32(x);
    return _mm256_min_epu32(v,_mm256_add_epi32(v,_mm256_set1_epi32(p)));
}
static inline __m256i fold_fp(__m512d x,uint32_t p) {
    __m256i a=to_int(x,p);
    return _mm256_min_epu32(a,_mm256_sub_epi32(_mm256_set1_epi32(p),a));
}
static inline __attribute__((always_inline))
uint32_t generate(Workspace *w,uint32_t p,int fold) {
    uint32_t *restrict cursor=w->pos, *restrict len=w->len;
    uint16_t *restrict stage=w->staging,*restrict buf=w->buf;
    uint32_t h=(p-1)/2, L=(h/S)&~1u;
    uint32_t u[S] __attribute__((aligned(64))), starts[S], ends[S];
    __m512d P=_mm512_set1_pd(p),inv=_mm512_set1_pd(1.0/p),one=_mm512_set1_pd(1);
    __m512d m[NV],v[NV];
    for(uint32_t i=0;i<S;i++) u[i]=1+i*L;
    for(int j=0;j<NV;j++){
        m[j]=_mm512_cvtepu32_pd(_mm256_load_si256((__m256i*)(u+8*j)));
        v[j]=one;
    }
    for(uint32_t t=0;t<L;t++)
        for(int j=0;j<NV;j++){
            v[j]=mul_fp(v[j],m[j],P,inv);
            m[j]=_mm512_add_pd(m[j],one);
        }
    uint32_t prod[S] __attribute__((aligned(64)));
    for(int j=0;j<NV;j++) _mm256_store_si256((__m256i*)(prod+8*j),to_int(v[j],p));
    uint64_t acc=1;
    for(int i=0;i<S;i++) {
        starts[i]=acc;
        acc=acc*prod[i]%p;
        ends[i]=acc;
    }
    for(uint32_t i=S*L+1;i<=h;i++){
        acc=acc*i%p;
        if(fold)put_folded(folded(acc,p),cursor,len,stage,buf);
        else put(w,(acc<<1)|(i&1));
    }
    if(acc*acc%p!=((h&1)?1:p-1)) fail("Wilson midpoint check failed");
    for(int j=0;j<NV;j++){
        m[j]=_mm512_cvtepu32_pd(_mm256_loadu_si256((__m256i*)(u+8*j)));
        v[j]=_mm512_cvtepu32_pd(_mm256_loadu_si256((__m256i*)(starts+8*j)));
    }
    for(uint32_t t=0;t<L;t++){
        for(int j=0;j<NV;j++) {
            v[j]=mul_fp(v[j],m[j],P,inv);
            m[j]=_mm512_add_pd(m[j],one);
            _mm256_store_si256((__m256i*)(u+8*j),fold?fold_fp(v[j],p):to_int(v[j],p));
        }
        if(fold){
            typedef uint16_t __attribute__((may_alias)) halfword;
            const halfword *z=(const halfword*)u;
            #pragma GCC unroll 128
            for(unsigned j=0;j<S;j++)put_one(z[2*j+1],z[2*j],cursor,len,stage,buf);
        }else{
            unsigned parity=1-(t&1);
            for(unsigned j=0;j<S;j++)put(w,(u[j]<<1)|parity);
        }
    }
    for(int j=0;j<S;j++) if(u[j]!=(fold?folded(ends[j],p):ends[j]))fail("segment endpoint check failed");
    return (uint32_t)acc;
}
#else
// Barrett reduction for the non-AVX backend. The product is below 2^60.
// For odd p, floor((2^64-1)/p) = floor(2^64/p).
static inline uint32_t reduce(uint64_t a,uint32_t p,uint64_t recip) {
    uint64_t q=((__uint128_t)a*recip)>>64;
    uint64_t x=a-q*p;
    return (uint32_t)(x>=p?x-p:x);
}
static inline __attribute__((always_inline))
uint32_t generate(Workspace *w,uint32_t p,int fold) {
    uint32_t *restrict cursor=w->pos, *restrict len=w->len;
    uint16_t *restrict stage=w->staging,*restrict buf=w->buf;
    const uint32_t h=(p-1)/2;
    const uint64_t recip=UINT64_MAX/p;
    uint64_t f=1;
    // Independent chains hide the multiply-high latency on scalar CPUs.
    // Product pass uses two reduction lanes per segment.
    enum { M=6 };
    const uint32_t L=(h/M)&~1u;
    uint64_t lo[M],hi[M],v[M],end[M];
    for(int j=0;j<M;j++) lo[j]=hi[j]=1;
    for(uint32_t t=1;t<=L;t+=2) {
        #pragma GCC unroll 6
        for(int j=0;j<M;j++){
            lo[j]=reduce(lo[j]*(t+j*L),p,recip);
            hi[j]=reduce(hi[j]*(t+j*L+1),p,recip);
        }
    }
    for(int j=0;j<M;j++){
        v[j]=f;
        f=reduce(reduce(lo[j]*hi[j],p,recip)*f,p,recip);
        end[j]=f;
    }
    for(uint32_t t=1;t<=L;t++){
        #pragma GCC unroll 6
        for(int j=0;j<M;j++)v[j]=reduce(v[j]*(t+j*L),p,recip);
        #pragma GCC unroll 6
        for(int j=0;j<M;j++) {
            if(fold)put_folded(folded(v[j],p),cursor,len,stage,buf);
            else put(w,(v[j]<<1)|(t&1));
        }
    }
    for(int j=0;j<M;j++)if(v[j]!=end[j])fail("segment endpoint check failed");
    for(uint32_t i=M*L+1;i<=h;i++){
        f=reduce(f*i,p,recip);
        if(fold)put_folded(folded(f,p),cursor,len,stage,buf);
        else put(w,(f<<1)|(i&1));
    }
    if(f*f%p!=((h&1)?1:p-1)) fail("Wilson midpoint check failed");
    return (uint32_t)f;
}
#endif
static __attribute__((noinline)) uint32_t emit(Workspace *w,uint32_t p) {
    return generate(w,p,0);
}
#ifdef USE_AVX2
// Four independent chains per vector. R=2^32, P=p, Q=-1/p (mod R).
// If 0<v<2p and m=iR mod p, the numerator below is divisible by R,
// is < 2p^2+Rp < 2^63, and its quotient is in (0,2p) and equals v*i mod p.
static inline __attribute__((always_inline))
__m256i step32(__m256i v,__m256i m,__m256i P,__m256i Q) {
    __m256i a=_mm256_mul_epu32(v,m);
    __m256i b=_mm256_mul_epu32(a,Q);
    return _mm256_srli_epi64(_mm256_add_epi64(a,_mm256_mul_epu32(b,P)),32);
}
static inline __attribute__((always_inline))
__m256i add32(__m256i a,__m256i b,__m256i P) {
    __m256i t=_mm256_add_epi32(a,b);
    return _mm256_min_epu32(t,_mm256_sub_epi32(t,P));
}
#ifndef CHAINS
#define CHAINS 5
#endif
static void avx2_folded(Workspace *w,uint32_t p) {
    enum {J=CHAINS,M=4*J};
    _Static_assert(CHAINS>=1 && CHAINS<=8,"AVX2 supports 1 to 8 groups");
    const uint32_t h=(p-1)/2,L=(h/M)&~1u;
    const uint64_t rho=(1ULL<<32)%p;
    uint32_t pinv=1;
    for(int k=0;k<5;k++)pinv*=2-p*pinv;
    __m256i P=_mm256_set1_epi64x(p),Q=_mm256_set1_epi64x(0u-pinv);
    __m256i one=_mm256_set1_epi64x(rho);
    __m256i v[J],m[J],diff[J],dd=_mm256_set1_epi64x(8*rho%p);
    uint64_t u[M] __attribute__((aligned(32))),d[M] __attribute__((aligned(32)));
    uint32_t end[M];
    for(unsigned i=0;i<M;i++) {
        uint64_t first=1+i*L;
        u[i]=(first*(first+1)%p)*rho%p;
        d[i]=(4*first+6)*rho%p;
    }
    for(unsigned i=0;i<J;i++){
        v[i]=_mm256_set1_epi64x(1);
        m[i]=_mm256_load_si256((__m256i*)(u+4*i));
        diff[i]=_mm256_load_si256((__m256i*)(d+4*i));
    }
    // Combine adjacent factors while finding the segment starting values.
    for(uint32_t t=0;t<L;t+=2) {
        #pragma GCC unroll 8
        for(unsigned j=0;j<J;j++){
            v[j]=step32(v[j],m[j],P,Q);
            m[j]=add32(m[j],diff[j],P);
            diff[j]=add32(diff[j],dd,P);
        }
    }
    for(unsigned i=0;i<J;i++)_mm256_store_si256((__m256i*)(u+4*i),v[i]);
    uint64_t prod=1;
    for(unsigned i=0;i<M;i++) {
        uint64_t start=prod;
        prod=prod*u[i]%p;
        end[i]=prod;
        u[i]=start;
        d[i]=(1+i*L)*rho%p;
    }
    uint32_t *restrict cursor=w->pos,*restrict len=w->len;
    uint16_t *restrict stage=w->staging,*restrict buf=w->buf;
    for(uint32_t i=M*L+1;i<=h;++i) {
        prod=prod*i%p;
        put_folded(folded(prod,p),cursor,len,stage,buf);
    }
    if(prod*prod%p!=((h&1)?1:p-1))fail("Wilson midpoint check failed");
    for(unsigned i=0;i<J;i++){
        v[i]=_mm256_load_si256((__m256i*)(u+4*i));
        m[i]=_mm256_load_si256((__m256i*)(d+4*i));
    }
    typedef uint16_t __attribute__((may_alias)) halfword;
    for(uint32_t t=0;t<L;t++) {
        #pragma GCC unroll 8
        for(unsigned j=0;j<J;j++){
            v[j]=step32(v[j],m[j],P,Q);
            m[j]=add32(m[j],one,P);
            __m256i z=_mm256_abs_epi32(_mm256_sub_epi32(v[j],P));
            z=_mm256_min_epu32(z,_mm256_sub_epi32(P,z));
            _mm256_store_si256((__m256i*)(u+4*j),z);
        }
        const halfword *z=(const halfword*)u;
        #pragma GCC unroll 32
        for(unsigned j=0;j<M;j++)put_one(z[4*j+1],z[4*j],cursor,len,stage,buf);
    }
    for(unsigned i=0;i<M;i++)if(u[i]!=folded(end[i],p))fail("segment endpoint check failed");
}
#endif
static __attribute__((noinline)) void emit_folded(Workspace *w,uint32_t p) {
#ifdef USE_AVX2
    avx2_folded(w,p);
#else
    generate(w,p,1);
#endif
}
static Result fast(Workspace *w,uint32_t p,int prof,uint32_t report){
    if(p<=4*S) return scalar(p);
    if(report>=MIN_FOLD){
        w->parts=(p>>17)+1;
        for(uint32_t j=0;j<w->parts;++j){
            w->pos[j]=j*BLOCK;
            w->len[j]=0;
        }
        double start=prof?omp_get_wtime():0;
        emit_folded(w,p);
        double split=prof?omp_get_wtime():0;
        int check=may_match(w,p,report>18?18:report);
        if(prof)fprintf(stderr,"p=%u emit %.3f count %.3f ns/step recheck=%d\n",
                       p,1e9*(split-start)/p,1e9*(omp_get_wtime()-split)/p,check);
        if(!check)return (Result){0,0};
    }
    w->parts=((p-1)>>15)+1;
    w->overflow=0;
    memset(w->pos,0,w->parts*4);
    double t=prof?omp_get_wtime():0;
    uint32_t mid=emit(w,p);flush(w);
    double tc=prof?omp_get_wtime():0;
    Result r=w->overflow||!pack(w,(p-1)/2,report)?(Result){0,0}:search(w,p,mid,report);
    if(!r.count){
        fprintf(stderr,"Exact scalar fallback at p=%u\n",p);
        r=scalar(p);
    }
    if(prof)fprintf(stderr,"p=%u emit %.3f count %.3f ns/step\n",p,1e9*(tc-t)/p,1e9*(omp_get_wtime()-tc)/p);
    return r;
}

static uint32_t arg(const char *s){
    char *end;
    errno=0;
    unsigned long v=strtoul(s,&end,10);
    if(errno||!*s||*end||v>LIMIT)fail("expected a decimal integer in [0,2^30]");
    return v;
}
int main(int argc,char **argv){
    if(argc!=4)fail("usage: a060427 lo hi report");
    uint32_t lo=arg(argv[1]),hi=arg(argv[2]),report=arg(argv[3]);
    if(lo>=hi||!report)fail("need lo < hi and report > 0");
    double t0=omp_get_wtime();
    uint8_t small[32769]={0};
    uint8_t *comp=calloc(hi-lo,1);
    if(!comp) fail("segment allocation");
    for(uint32_t i=2;i*i<hi;++i)if(!small[i]){
        for(uint32_t j=i*i;j<=32768;j+=i)small[j]=1;
        uint32_t j=(lo+i-1)/i*i;
        if(j<i*i)j=i*i;
        for(;j<hi;j+=i)comp[j-lo]=1;
    }
    uint32_t np=0;
    for(uint32_t i=lo;i<hi;i++) if(i>=2&&!comp[i-lo])np++;
    uint32_t *pr=alloc_space((size_t)np*4);
    np=0;
    for(uint32_t i=lo;i<hi;i++) if(i>=2&&!comp[i-lo])pr[np++]=i;
    free(comp);
    double t1=omp_get_wtime();
    uint64_t steps=0;
    int prof=getenv("PROF")!=NULL;
    int verbose=getenv("VERBOSE")!=NULL;
    unsigned done=0;
    int workers=omp_get_max_threads();
    if(!getenv("OMP_NUM_THREADS") && workers>4)workers=4;
    if(workers>(int)np)workers=(int)np;
    if(!workers)workers=1;
    fprintf(stderr,"backend=%s min_fold=%u workers=%d range=[%u,%u) report=%u\n",BACKEND,(unsigned)MIN_FOLD,workers,lo,hi,report);
    #pragma omp parallel num_threads(workers) reduction(+:steps)
    {
        Workspace w=setup(np?pr[np-1]:0);
        #pragma omp for schedule(dynamic,1)
        for(uint32_t i=0;i<np;i++){
            uint32_t p=pr[i];
            Result r=fast(&w,p,prof,report);
            steps+=p-1;
            if(verbose) {
                unsigned k;
                #pragma omp atomic capture
                k=++done;
                if(k%100==0) fprintf(stderr,"%u/%u primes, t=%.1fs\n",k,np,omp_get_wtime()-t1);
            }
            if(r.count>=report){
                #pragma omp critical
                { if(printf("p=%u count=%u value=%u\n",p,r.count,r.value)<0||fflush(stdout))fail("output failed"); }
            }
        }
        release(w);
    }
    double t2=omp_get_wtime();
    fprintf(stderr,"primes=%u steps=%"PRIu64" sieve=%.6f scan=%.6f total=%.6f ns/step=%.4f\n",np,steps,t1-t0,t2-t1,t2-t0,steps?1e9*(t2-t1)/steps:0);
    free(pr);
    return 0;
}
