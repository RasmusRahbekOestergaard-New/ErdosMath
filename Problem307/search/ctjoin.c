/* Erdos 307: core/tail search for the sets whose largest prime lies in (B1, B2].
 *
 * Same setting as coretail.c: S = C u T, C = primes of S that are <= X0 (enumerated depth-first),
 * T = the j primes of S above X0 (the tail), condition (L) at the core primes is the XOR equation
 *     sum_{t in T} V[t] = sum_{c in C} L[c]   on the coordinates of C,
 * and (L) at the tail primes is checked on each hit.  Here the largest tail prime must lie in
 * S2 = (B1, B2]; the sets with every prime <= B1 are exactly what coretail.c covers with B = B1.
 * That restriction is a strong mass condition: everything except the largest prime must sum to
 * more than 2 - 1/B1.
 *
 * Tail: the first j - 2 primes are looped over.  For the last two (a < b, b in S2):
 *   - if the range of a is short (<= LOOPMAX), loop over a and find b by a hash lookup in S2;
 *   - otherwise the state (core, earlier tail primes, need, target) is deferred.  Deferred states
 *     are collected in a buffer, indexed by the bits of their target on the first GJ odd primes,
 *     and joined in one pass against every pair (a, b) with b in S2: for each a, the b in S2 are
 *     run through in order of their signature, so the state buckets are visited with locality.
 *     Each match on the GJ bits is checked in full (a >= start, mass, all core coordinates).
 * j = 1: one lookup in S2 per core.
 *
 * Usage: ctjoin k X0 B1 B2 j [count]
 * Env: THRESH (testing), SHARD/NSHARD/SDEPTH (as bounded.c), GB (lookup hash bits, default:
 *      forced primes, at most 24), GJ (join key bits, default 26), LOOPMAX (default 2000),
 *      BUF (deferred states per join pass, default 2^24), JP (cache blocks of the join: 2^JP,
 *      default 8), VERBOSE (time of each join pass on stderr).
 * Output: "SURV p1 ... pk" for every set passing (L) everywhere, and a DONE line with counters.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <sys/mman.h>
static double now(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec + 1e-9 * ts.tv_nsec; }
static double tjoin = 0;

#define MAXA 128
#define NW 2
static int k, j, na, nt, nwa, c, i1;              /* tail indices >= i1 are the primes in S2 */
static long X0, B1, B2;
static int ap[MAXA];
static double ainv[MAXA], apre[MAXA + 1];
static uint64_t AL[MAXA][NW];
static int *tp; static double *tinv, *tpre; static uint64_t (*tv)[NW];
static int GB = -1, GJ = 26; static uint64_t GM, GMJ; static int *bstart, *bitem;
static const double EPS = 1e-12;
static double TH = 2.0, tailmax;
static int countonly = 0, shard = 0, nshard = 1, sdepth = 1, LOOPMAX = 2000; static long long shardctr = 0;
static long long ncores = 0, nlcore = 0, nsurv = 0, nodes = 0, nlook = 0, nloopit = 0, ndefer = 0,
                 nr2 = 0, npass = 0, ncand = 0, nfallback = 0;
static int cur[128], tt[16];
static int *cntle;

static long legendre(long a, long p) {
  a %= p; if (a < 0) a += p; if (a == 0) return 0;
  long r = 1, b = a, e = (p - 1) / 2;
  while (e) { if (e & 1) r = r * b % p; b = b * b % p; e >>= 1; }
  return r == 1 ? 1 : -1;
}
static inline int tlim(int s, double need) {      /* first tail index >= s with 1/t <= need */
  if (need <= 0) return nt;
  double tmax = 1.0 / need; int lo = s, hi = nt;
  while (lo < hi) { int md = (lo + hi) >> 1; if (tp[md] < tmax) lo = md + 1; else hi = md; }
  return lo;
}
static inline int tcount(double need) {           /* number of tail primes t with t < 1/need */
  if (need <= 0) return nt;
  double T = 1.0 / need; if (T > (double)B2) return nt;
  long tl = (long)T; if ((double)tl == T) tl--;
  return cntle[tl];
}
static void hit(void) {
  nlcore++;
  for (int a = 0; a < j; a++) {
    long t = tp[tt[a]], pr = 1;
    for (int q = 0; q < c; q++) pr = pr * (ap[cur[q]] % t) % t;
    for (int b = 0; b < j; b++) if (b != a) pr = pr * (tp[tt[b]] % t) % t;
    if (legendre(pr, t) != 1) return;
  }
  nsurv++;
  printf("SURV"); for (int q = 0; q < c; q++) printf(" %d", ap[cur[q]]);
  for (int a = 0; a < j; a++) printf(" %d", tp[tt[a]]);
  printf("\n"); fflush(stdout);
}
static inline int eqm(const uint64_t *v, const uint64_t *tg, const uint64_t *m) {
  for (int w = 0; w < nwa; w++) if ((v[w] & m[w]) != tg[w]) return 0;
  return 1;
}

/* ---- deferred states and the join ---- */
typedef struct { uint64_t tg[NW], mem[NW]; double need; int s; int pre[8]; } state_t;
static state_t *buf; static long long nbuf = 0, BUF = 1LL << 24;
static int *sigord; static uint32_t *sigb; static int JP = 8, *grp;                               /* S2 indices sorted by signature on GJ bits */
static uint32_t *jstart; static state_t *jst;     /* states bucketed by key */

static void set_core_from_mem(const uint64_t *mem) {
  int q = 0; for (int i = 0; i < na; i++) if (mem[i >> 6] >> (i & 63) & 1) cur[q++] = i;
}
static void joinpass(void) {
  if (nbuf == 0) return;
  npass++; double t0 = now(); long long c0 = ncand;
  int savecur[128], savett[16];                   /* the join can run in the middle of the DFS */
  memcpy(savecur, cur, sizeof cur); memcpy(savett, tt, sizeof tt);
  long long nb = 1LL << GJ;
  memset(jstart, 0, (nb + 1) * sizeof(uint32_t));
  for (long long q = 0; q < nbuf; q++) jstart[((buf[q].tg[0] & GMJ) >> 1) + 1]++;
  for (long long b = 0; b < nb; b++) jstart[b + 1] += jstart[b];
  uint32_t *fill = malloc(nb * sizeof(uint32_t)); memcpy(fill, jstart, nb * sizeof(uint32_t));
  for (long long q = 0; q < nbuf; q++) jst[fill[(buf[q].tg[0] & GMJ) >> 1]++] = buf[q];
  free(fill);
  int smin = nt; for (long long q = 0; q < nbuf; q++) if (buf[q].s < smin) smin = buf[q].s;
  /* cache blocking: block beta = top JP bits of the key; for a fixed a the b with key in beta are
     the run of sigord whose signature has top bits beta ^ top(sig(a)) */
  int SH = GJ - JP;
  for (int beta = 0; beta < (1 << JP); beta++)
  for (int a = smin; a < nt - 1; a++) {
    uint32_t ka = (uint32_t)((tv[a][0] & GMJ) >> 1);
    int tb = beta ^ (int)(ka >> SH);
    for (int q = grp[tb]; q < grp[tb + 1]; q++) {
      uint32_t key = ka ^ sigb[q];
      uint32_t z0 = jstart[key], z1 = jstart[key + 1];
      if (z0 == z1) continue;
      int b = sigord[q]; if (b <= a) continue;
      for (uint32_t z = z0; z < z1; z++) {
        const state_t *st = &jst[z];
        if (a < st->s) continue;
        ncand++;
        if (st->need > 0 && tinv[a] + tinv[b] <= st->need) continue;
        uint64_t m[NW], x[NW];
        for (int w = 0; w < nwa; w++) { m[w] = st->mem[w] & ~(w == 0 ? 1ULL : 0ULL); x[w] = tv[a][w] ^ tv[b][w]; }
        if (!eqm(x, st->tg, m)) continue;
        set_core_from_mem(st->mem);
        for (int d = 0; d < j - 2; d++) tt[d] = st->pre[d];
        tt[j - 2] = a; tt[j - 1] = b; hit();
      }
    }
  }
  tjoin += now() - t0;
  if (getenv("VERBOSE")) fprintf(stderr, "pass %lld states %lld candidates %lld %.1fs\n", npass, nbuf, ncand - c0, now() - t0);
  nbuf = 0;
  memcpy(cur, savecur, sizeof cur); memcpy(tt, savett, sizeof tt);
}

/* r = 1: one prime e in S2 with index >= s and 1/t > need */
static inline void last1(int s, double need, const uint64_t *tg, const uint64_t *m, int d) {
  int lo = s > i1 ? s : i1, lim = tcount(need);
  if (lim <= lo) return;
  nlook++;
  if (countonly) return;
  uint64_t key = (tg[0] & GM) >> 1;
  for (int q = bstart[key]; q < bstart[key + 1]; q++) {
    int e = bitem[q]; if (e < lo) continue; if (e >= lim) break;
    if (eqm(tv[e], tg, m)) { tt[d] = e; hit(); }
  }
}

static uint64_t curmem[NW];
static void tail(int r, int s, double need, const uint64_t *tg, const uint64_t *m) {
  int d = j - r;
  if (r == 1) { last1(s, need, tg, m, d); return; }
  if (r == 2) {
    /* a in [s, aend): need some b >= max(a+1, i1) with 1/a + 1/b > need */
    int aend;
    double x = need - tinv[i1];
    int a1 = x <= 0 ? i1 : tlim(s, x); if (a1 > i1) a1 = i1;
    if (a1 < i1) aend = a1;
    else aend = need <= 0 ? nt - 1 : tlim(i1, need / 2);
    if (aend > nt - 1) aend = nt - 1;
    if (aend <= s) return;
    nr2++;
    if (aend - s > LOOPMAX && !countonly && (m[0] & GMJ) == GMJ) {
      state_t *st = &buf[nbuf++];
      for (int w = 0; w < NW; w++) { st->tg[w] = tg[w]; st->mem[w] = curmem[w]; }
      st->need = need; st->s = s; for (int q = 0; q < d; q++) st->pre[q] = tt[q];
      ndefer++;
      if (nbuf == BUF) joinpass();
      return;
    }
    if (aend - s > LOOPMAX) { ndefer++; if (countonly) return; nfallback++; }
    uint64_t t2[NW];
    for (int a = s; a < aend; a++) {
      nloopit++;
      tt[d] = a;
      for (int w = 0; w < nwa; w++) t2[w] = tg[w] ^ (tv[a][w] & m[w]);
      last1(a + 1, need - tinv[a], t2, m, d + 1);
    }
    return;
  }
  uint64_t t2[NW];
  for (int t = s; t <= nt - r; t++) {
    int last = t + r - 1 > i1 ? t + r - 1 : i1;
    if (need > 0 && tpre[t + r - 1] - tpre[t] + tinv[last] <= need) break;
    tt[d] = t;
    for (int w = 0; w < nwa; w++) t2[w] = tg[w] ^ (tv[t][w] & m[w]);
    tail(r - 1, t + 1, need - tinv[t], t2, m);
  }
}

static void dfs(int d, int i, double mass, const uint64_t *acc, const uint64_t *msk) {
  nodes++;
  if (d == c) {
    double need = TH - EPS - mass;
    if (tailmax <= need) return;
    ncores++;
    uint64_t tg[NW];
    for (int w = 0; w < nwa; w++) tg[w] = acc[w] & msk[w];
    for (int w = 0; w < NW; w++) curmem[w] = msk[w];
    for (int q = 0; q < c; q++) if (ap[cur[q]] == 2) curmem[0] |= 1;   /* bit 0: prime 2 */
    if ((msk[0] & GM) != GM) { fprintf(stderr, "core lacks forced bits\n"); exit(1); }
    tail(j, 0, need, tg, msk);
    return;
  }
  int r = c - d; uint64_t a2[NW], m2[NW];
  for (int x = i; x <= na - r; x++) {
    if (mass + apre[x + r] - apre[x] + tailmax <= TH - EPS) break;
    if (d == sdepth && (shardctr++ % nshard) != shard) continue;
    cur[d] = x;
    for (int w = 0; w < nwa; w++) { a2[w] = acc[w] ^ AL[x][w]; m2[w] = msk[w]; }
    if (ap[x] != 2) m2[x >> 6] |= 1ULL << (x & 63);
    dfs(d + 1, x + 1, mass + ainv[x], a2, m2);
  }
}

static int cmpsig(const void *pa, const void *pb) {
  uint64_t x = (tv[*(const int *)pa][0] & GMJ) >> 1, y = (tv[*(const int *)pb][0] & GMJ) >> 1;
  return x < y ? -1 : x > y;
}

int main(int argc, char **argv) {
  if (argc < 6) { fprintf(stderr, "usage: ctjoin k X0 B1 B2 j [count]\n"); return 1; }
  k = atoi(argv[1]); X0 = atol(argv[2]); B1 = atol(argv[3]); B2 = atol(argv[4]); j = atoi(argv[5]); c = k - j;
  countonly = argc > 6 && !strcmp(argv[6], "count");
  if (getenv("THRESH")) TH = atof(getenv("THRESH"));
  if (getenv("GB")) GB = atoi(getenv("GB"));
  if (getenv("GJ")) GJ = atoi(getenv("GJ"));
  if (getenv("LOOPMAX")) LOOPMAX = atoi(getenv("LOOPMAX"));
  if (getenv("BUF")) BUF = atoll(getenv("BUF"));
  if (getenv("NSHARD")) { nshard = atoi(getenv("NSHARD")); shard = atoi(getenv("SHARD")); }
  sdepth = getenv("SDEPTH") ? atoi(getenv("SDEPTH")) : (c > 4 ? c - 4 : 0);
  if (j < 1 || j > 10 || c < 1 || B1 < X0 || B2 <= B1) { fprintf(stderr, "bad arguments\n"); return 1; }
  char *sv = calloc(B2 + 1, 1); long ntcap = 1024; tp = malloc(ntcap * sizeof(int));
  for (long i = 2; i <= B2; i++) if (!sv[i]) {
    if (i <= X0) { if (na == MAXA) { fprintf(stderr, "X0 too big\n"); return 1; } ap[na++] = i; }
    else { if (nt == ntcap) { ntcap *= 2; tp = realloc(tp, ntcap * sizeof(int)); } tp[nt++] = i; }
    if (i <= B2 / i) for (long q = i * i; q <= B2; q += i) sv[q] = 1;
  }
  free(sv);
  cntle = malloc((B2 + 1) * sizeof(int));
  { int q = 0; for (long x = 0; x <= B2; x++) { if (q < nt && tp[q] == x) q++; cntle[x] = q; } }
  i1 = cntle[B1];
  nwa = (na + 63) / 64;
  if (j - 1 > i1 || i1 >= nt) { printf("DONE k %d X0 %ld B1 %ld B2 %ld j %d: empty range\n", k, X0, B1, B2, j); return 0; }
  for (int i = 0; i < na; i++) { ainv[i] = 1.0 / ap[i]; apre[i + 1] = apre[i] + ainv[i]; }
  for (int x = 0; x < na; x++) for (int i = 0; i < na; i++)
    if (i != x && ap[i] != 2 && legendre(ap[x], ap[i]) == -1) AL[x][i >> 6] |= 1ULL << (i & 63);
  tinv = malloc((nt + 1) * sizeof(double)); tpre = calloc(nt + 1, sizeof(double)); tv = calloc(nt + 1, sizeof *tv);
  for (int t = 0; t < nt; t++) {
    tinv[t] = 1.0 / tp[t]; tpre[t + 1] = tpre[t] + tinv[t];
    for (int i = 1; i < na; i++) if (legendre(tp[t], ap[i]) == -1) tv[t][i >> 6] |= 1ULL << (i & 63);
  }
  tailmax = tpre[j - 1] + tinv[i1];                /* j - 1 smallest tail primes and the smallest in S2 */
  if (GB < 0) {
    GB = 0;
    while (GB + 1 < na && GB + 1 < c && apre[c + 1] - ainv[GB + 1] + tailmax <= TH - EPS) GB++;
    if (GB > 24) GB = 24;
    if (GB < 1) GB = 1;
  }
  if (GB + 1 > na) GB = na - 1;
  if (GJ + 1 > na) GJ = na - 1;
  if (GJ > 30) GJ = 30;
  GM = ((1ULL << GB) - 1) << 1; GMJ = ((1ULL << GJ) - 1) << 1;
  long nb = 1L << GB; bstart = calloc(nb + 1, sizeof(int)); bitem = malloc((nt + 1) * sizeof(int));
  for (int t = i1; t < nt; t++) bstart[((tv[t][0] & GM) >> 1) + 1]++;
  for (long s = 0; s < nb; s++) bstart[s + 1] += bstart[s];
  int *fill = malloc(nb * sizeof(int)); memcpy(fill, bstart, nb * sizeof(int));
  for (int t = i1; t < nt; t++) { long s = (tv[t][0] & GM) >> 1; bitem[fill[s]++] = t; }   /* ascending */
  free(fill);
  if (j >= 2 && !countonly) {
    buf = malloc(BUF * sizeof(state_t)); jst = malloc(BUF * sizeof(state_t));
    size_t jsz = (((size_t)1 << GJ) + 1) * sizeof(uint32_t), hp = 1 << 21;
    jstart = aligned_alloc(hp, (jsz + hp - 1) / hp * hp);
    madvise(jstart, (jsz + hp - 1) / hp * hp, MADV_HUGEPAGE);
    sigord = malloc((nt - i1) * sizeof(int));
    for (int t = i1; t < nt; t++) sigord[t - i1] = t;
    qsort(sigord, nt - i1, sizeof(int), cmpsig);
    sigb = malloc((nt - i1) * sizeof(uint32_t));
    for (int q = 0; q < nt - i1; q++) sigb[q] = (uint32_t)((tv[sigord[q]][0] & GMJ) >> 1);
    if (getenv("JP")) JP = atoi(getenv("JP"));
    if (JP > GJ) JP = GJ;
    grp = calloc((1 << JP) + 1, sizeof(int));      /* grp[g] = first q with top bits of sigb[q] >= g */
    for (int g = 0, q = 0; g <= (1 << JP); g++) { while (q < nt - i1 && (int)(sigb[q] >> (GJ - JP)) < g) q++; grp[g] = q; }
  }
  uint64_t acc[NW] = {0}, msk[NW] = {0};
  dfs(0, 0, 0.0, acc, msk);
  if (j >= 2 && !countonly) joinpass();
  printf("DONE k %d X0 %ld B1 %ld B2 %ld j %d shard %d/%d cores %lld Lcore %lld L-survivors %lld "
         "nodes %lld r2states %lld loopits %lld lookups %lld deferred %lld fallback %lld passes %lld candidates %lld jointime %.0f GB %d GJ %d LOOPMAX %d\n",
         k, X0, B1, B2, j, shard, nshard, ncores, nlcore, nsurv, nodes, nr2, nloopit, nlook, ndefer, nfallback, npass, ncand, tjoin, GB, GJ, LOOPMAX);
  return 0;
}
