// Erdős #1056 / OEIS A060427, AVX-512 version, one prime per thread. Build: gcc -O3 -march=native -fopenmp -DNV=8 -DSHIFT=16 -DBIGP -o a060427 a060427_avx512.c
// For each prime p in [lo, hi): c(p) = max over residues r of #{1 <= m <= p-1 : m! = r mod p}.
// Prints primes with c(p) >= report. Works for p < 2^30.
//
// The range 1..p-1 is cut into S = 8*NV segments, one per vector lane.
//   Pass A: each lane multiplies its own segment (independent chains), giving segment products;
//           prefix products then give each lane's starting value (s*L)!.
//   Pass B: each lane walks its segment again from that start, emitting every m! mod p.
// Mulmod in doubles: hi = v*m, lo = fma(v,m,-hi) (exact product hi+lo), q = floor(hi/p),
// r = fma(-q,p,hi) + lo (exact), then one correction each way.
// Values are bucketed by their high bits; each bucket is counted in a small L1-resident table.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <immintrin.h>
#include <omp.h>
#ifdef __linux__
#include <sys/mman.h>
#endif
#ifndef NV
#define NV 4
#endif
#define S (8 * NV)
#ifndef SHIFT
#define SHIFT 15
#endif
#if SHIFT > 16
#error "SHIFT must be <= 16 (bucket entries are 16-bit)"
#endif
typedef uint16_t low_t;

static uint8_t *sieve_upto(uint64_t n) {
  uint8_t *c = calloc(n + 1, 1); c[0] = c[1] = 1;
  for (uint64_t i = 2; i * i <= n; i++) if (!c[i]) for (uint64_t j = i * i; j <= n; j += i) c[j] = 1;
  return c;
}

static inline uint64_t mulmod(uint64_t a, uint64_t b, uint64_t p) { return (uint64_t)((unsigned __int128)a * b % p); }

static int slow_count(uint64_t p, uint64_t *val) {
  uint8_t *cnt = calloc(p, 1); uint64_t v = 1; int best = 0;
  for (uint64_t m = 1; m < p; m++) { v = mulmod(v, m, p); if (++cnt[v] > best) { best = cnt[v]; *val = v; } }
  free(cnt); return best;
}

static inline __m512d mm(__m512d v, __m512d m, __m512d P, __m512d PI) {
  __m512d hi = _mm512_mul_pd(v, m);
#ifdef BIGP
  __m512d lo = _mm512_fmsub_pd(v, m, hi);
#endif
  __m512d q = _mm512_roundscale_pd(_mm512_mul_pd(hi, PI), _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC);
#ifdef BIGP
  __m512d r = _mm512_add_pd(_mm512_fnmadd_pd(q, P, hi), lo);
#else
  __m512d r = _mm512_fnmadd_pd(q, P, hi);
#endif
  r = _mm512_mask_add_pd(r, _mm512_cmp_pd_mask(r, _mm512_setzero_pd(), _CMP_LT_OQ), r, P);
  r = _mm512_mask_sub_pd(r, _mm512_cmp_pd_mask(r, P, _CMP_GE_OQ), r, P);
  return r;
}

typedef struct { low_t *buf; uint32_t *pos; uint32_t cap, nparts; low_t (*wc)[32]; uint8_t *wcn; int ovf; } Bucket;

static inline void bucket_put(Bucket *b, uint32_t r) {
  uint32_t part = r >> SHIFT;
  uint32_t n = b->wcn[part];
  b->wc[part][n] = (low_t)(r & ((1u << SHIFT) - 1));
  if (++n == 32) {
    uint32_t k = b->pos[part];
    if (k + 32 <= b->cap) _mm512_stream_si512((__m512i *)(b->buf + (uint64_t)part * b->cap + k), _mm512_load_si512((void *)b->wc[part]));
    else b->ovf = 1;
    b->pos[part] = k + 32; n = 0;
  }
  b->wcn[part] = n;
}
static void bucket_flush(Bucket *b) {
  _mm_sfence();
  for (uint32_t part = 0; part < b->nparts; part++) {
    uint32_t k = b->pos[part], n = b->wcn[part];
    if (k + n > b->cap) { b->ovf = 1; continue; }
    memcpy(b->buf + (uint64_t)part * b->cap + k, b->wc[part], n * sizeof(low_t));
    b->pos[part] = k + n;
  }
}
static int count_bucket(Bucket *b, uint8_t *cnt, uint64_t *val) {
  int best = 0;
  for (uint32_t part = 0; part < b->nparts; part++) {
    if (b->ovf) return -1;
    memset(cnt, 0, 1 << SHIFT);
    low_t *q = b->buf + (uint64_t)part * b->cap;
    uint32_t n = b->pos[part];
    for (uint32_t i = 0; i < n; i++) cnt[q[i]]++;
    __m512i mx = _mm512_setzero_si512();
    for (int i = 0; i < (1 << SHIFT); i += 64) mx = _mm512_max_epu8(mx, _mm512_load_si512((void *)(cnt + i)));
    uint8_t t[64]; _mm512_storeu_si512((void *)t, mx);
    int pm = 0; for (int i = 0; i < 64; i++) if (t[i] > pm) pm = t[i];
    if (pm > best) {
      best = pm;
      for (int i = 0; i < (1 << SHIFT); i++) if (cnt[i] == pm) { *val = ((uint64_t)part << SHIFT) | i; break; }
    }
  }
  return best;
}

// one prime: fills buckets with all m! mod p, m = 1..p-1
static void emit_all(uint64_t p, Bucket *b) {
  uint64_t n = p - 1, L = (n + S - 1) / S;
  uint64_t cntl[S], nmin = L;
  double pd = (double)p;
  for (int s = 0; s < S; s++) {
    uint64_t st = (uint64_t)s * L;
    cntl[s] = st >= n ? 0 : (n - st < L ? n - st : L);
    if (cntl[s] < nmin) nmin = cntl[s];
  }
  __m512d P = _mm512_set1_pd(pd), PI = _mm512_set1_pd(1.0 / pd), ONE = _mm512_set1_pd(1.0);
  __m512d M0[NV], V[NV], M[NV];
  double tmp[S] __attribute__((aligned(64)));
  for (int s = 0; s < S; s++) tmp[s] = (double)((uint64_t)s * L + 1);
  for (int j = 0; j < NV; j++) M0[j] = _mm512_load_pd(tmp + 8 * j);
  // Pass A: segment products over the first nmin steps (vector), rest scalar
  for (int j = 0; j < NV; j++) { V[j] = ONE; M[j] = M0[j]; }
  for (uint64_t t = 0; t < nmin; t++)
    for (int j = 0; j < NV; j++) { V[j] = mm(V[j], M[j], P, PI); M[j] = _mm512_add_pd(M[j], ONE); }
  uint64_t seg[S];
  for (int j = 0; j < NV; j++) { _mm512_store_pd(tmp + 8 * j, V[j]); }
  for (int s = 0; s < S; s++) {
    uint64_t v = (uint64_t)tmp[s];
    for (uint64_t t = nmin; t < cntl[s]; t++) v = mulmod(v, (uint64_t)s * L + 1 + t, p);
    seg[s] = v;
  }
  uint64_t start[S]; uint64_t acc = 1;
  for (int s = 0; s < S; s++) { start[s] = acc; acc = mulmod(acc, seg[s], p); }
  // acc = (p-1)! = -1 mod p (Wilson) -- sanity check
  if (acc != p - 1) { fprintf(stderr, "Wilson check failed for p=%llu\n", (unsigned long long)p); exit(2); }
  // Pass B: emit
  for (int s = 0; s < S; s++) tmp[s] = (double)start[s];
  for (int j = 0; j < NV; j++) { V[j] = _mm512_load_pd(tmp + 8 * j); M[j] = M0[j]; }
  uint32_t rr[S] __attribute__((aligned(64)));
  for (uint64_t t = 0; t < nmin; t++) {
    for (int j = 0; j < NV; j++) {
      V[j] = mm(V[j], M[j], P, PI); M[j] = _mm512_add_pd(M[j], ONE);
      _mm256_store_si256((__m256i *)(rr + 8 * j), _mm512_cvttpd_epi32(V[j]));
    }
    for (int s = 0; s < S; s++) bucket_put(b, rr[s]);
  }
  for (int j = 0; j < NV; j++) _mm512_store_pd(tmp + 8 * j, V[j]);
  for (int s = 0; s < S; s++) {
    uint64_t v = (uint64_t)tmp[s];
    for (uint64_t t = nmin; t < cntl[s]; t++) { v = mulmod(v, (uint64_t)s * L + 1 + t, p); bucket_put(b, (uint32_t)v); }
  }
}

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: %s lo hi report\n", argv[0]); return 1; }
  uint64_t lo = strtoull(argv[1], 0, 10), hi = strtoull(argv[2], 0, 10);
  int report = atoi(argv[3]);
  if (hi >= (1ULL << 30) || lo < 2 * S * S) { fprintf(stderr, "need %d <= lo, hi < 2^30\n", 2 * S * S); return 1; }
  uint8_t *comp = sieve_upto(hi);
  uint64_t np = 0; for (uint64_t p = lo; p < hi; p++) np += !comp[p];
  uint64_t *pr = malloc((np + 1) * sizeof(uint64_t)); np = 0;
  for (uint64_t p = lo; p < hi; p++) if (!comp[p]) pr[np++] = p;
  free(comp);
  double t0 = omp_get_wtime();
  uint64_t total_steps = 0, done = 0;
  #pragma omp parallel reduction(+:total_steps)
  {
    uint32_t maxparts = (uint32_t)(hi >> SHIFT) + 2;
    uint32_t cap = ((1u << SHIFT) + 16 * (1u << (SHIFT / 2)) + 256 + 31) & ~31u;
    Bucket b;
    size_t sz = ((uint64_t)maxparts * cap * sizeof(low_t) + (1 << 21) - 1) & ~(size_t)((1 << 21) - 1);
    b.buf = aligned_alloc(1 << 21, sz);
#ifdef MADV_HUGEPAGE
    madvise(b.buf, sz, MADV_HUGEPAGE);
#endif
    b.pos = malloc(maxparts * sizeof(uint32_t)); b.cap = cap;
    b.wc = aligned_alloc(64, (size_t)maxparts * 64); b.wcn = malloc(maxparts);
    uint8_t *cnt = aligned_alloc(64, 1 << SHIFT);
    #pragma omp for schedule(dynamic, 1)
    for (uint64_t i = 0; i < np; i++) {
      uint64_t p = pr[i], val = 0;
      b.nparts = (uint32_t)(p >> SHIFT) + 1;
      memset(b.pos, 0, b.nparts * sizeof(uint32_t)); memset(b.wcn, 0, b.nparts); b.ovf = 0;
      double ta = omp_get_wtime();
      emit_all(p, &b); bucket_flush(&b);
      double tb = omp_get_wtime();
      int c = count_bucket(&b, cnt, &val);
      double tc = omp_get_wtime();
      if (getenv("PROF")) fprintf(stderr, "emit %.3f count %.3f ns/step\n", 1e9*(tb-ta)/p, 1e9*(tc-tb)/p);
      if (c < 0) c = slow_count(p, &val);
      total_steps += p;
      if (c >= report) {
        #pragma omp critical
        { printf("p=%llu count=%d value=%llu\n", (unsigned long long)p, c, (unsigned long long)val); fflush(stdout); }
      }
      if (getenv("VERBOSE")) {
        uint64_t d;
        #pragma omp atomic capture
        d = ++done;
        if (d % 1000 == 0) fprintf(stderr, "%llu/%llu primes, t=%.0fs\n", (unsigned long long)d, (unsigned long long)np, omp_get_wtime() - t0);
      }
    }
  }
  double s = omp_get_wtime() - t0;
  fprintf(stderr, "primes=%llu steps=%.3g time=%.1fs ns/step(total, all threads)=%.3f\n",
          (unsigned long long)np, (double)total_steps, s, 1e9 * s / total_steps);
}
