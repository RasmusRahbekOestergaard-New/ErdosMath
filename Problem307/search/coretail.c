/* Erdos 307: core/tail search over sets S of exactly k primes with sum 1/p > 2 and all primes <= B.
 *
 * Split S = C u T with C = S n A, A = primes <= X0 (the core) and T = the j primes of S in (X0, B]
 * (the tail).  The case j = 0 is bounded.c with X = X0.  For j >= 1 the core is enumerated
 * depth-first (mass pruning with the j smallest possible tail primes) and the tail is solved, not
 * enumerated: condition (L) at the core primes reads
 *     (sum over t in T of V[t]) AND mask(C) = (sum over c in C of L[c]) AND mask(C),
 * where V[t] is the Legendre vector of the tail prime t over the odd primes of A.  The last tail
 * prime is found by a hash lookup on the bits of the first GB odd primes (3, 5, 7, ...), which
 * every core contains in the runs we make (otherwise the code falls back to a linear scan, and
 * reports how often).  Condition (L) at the tail primes themselves is checked on each hit.
 * Every set passing (L) everywhere is printed as "SURV p1 ... pk"; check_bounded.py does the
 * exact square test.  "sets" counts all (C, T) with sum > 2 - EPS (an exact count of the search
 * space, done with binary searches for the last tail prime).
 *
 * Usage: coretail k X0 B j [count]
 * Env: THRESH (testing only), GB2 (bits of the pair-table key, default max(GB, 25); a core that
 *      lacks one of those primes uses the plain loop instead of the pair table), GB (hash bits; default: the number of leading odd primes that are
 *      forced into every core by mass, at most 24), SHARD/NSHARD/SDEPTH as in bounded.c,
 *      PAIR (default 1): for j >= 2, a table of all pairs of tail primes keyed by the XOR of their
 *      signatures (NT^2/2 entries, built only if that is at most PAIRMAX).  For the last two tail
 *      primes the bucket is scanned instead of looping over the smaller one whenever the bucket is
 *      shorter.  Pairs found this way under a mass restriction are not added to "sets"; their
 *      number of calls is reported as "uncounted" (so "sets" is exact only if uncounted = 0).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define MAXA 256
#ifndef NW
#define NW 4                                    /* words per vector over A: NW*64 >= #primes <= X0 */
#endif
static int k, j, na, nt, nwa, c;                 /* c = k - j core elements */
static long X0, B;
static int ap[MAXA];
static double ainv[MAXA], apre[MAXA + 1];
static uint64_t AL[MAXA][NW];
static int *tp; static double *tinv, *tpre; static uint64_t (*tv)[NW];
static int GB = 17, GB2 = 25; static uint64_t GM, GM2; static int *bstart, *bitem;
static const double EPS = 1e-12;
static double TH = 2.0, tailmax[16];
static int countonly = 0, shard = 0, nshard = 1, sdepth = 1; static long long shardctr = 0;
static unsigned __int128 nsets = 0;
static long long nuncounted = 0, npairpath = 0, ncores = 0, nlcore = 0, nsurv = 0, nfallback = 0, nodes = 0;
static int cur[128], tt[16];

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

static int *cntle;                                /* cntle[x] = number of tail primes <= x, x <= B */
static inline int tcount(double need) {           /* number of tail primes t with t < 1/need */
  if (need <= 0) return nt;
  double T = 1.0 / need; if (T > (double)B) return nt;
  long tl = (long)T; if ((double)tl == T) tl--;   /* largest integer < T */
  return cntle[tl];
}
static void hit(void) {
  nlcore++;
  /* (L) at each tail prime: prod of the other elements is a QR mod t */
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

/* pair table: all tail index pairs (a < b < np2) bucketed by sig(a) ^ sig(b) */
static long long PAIRMAX = 400000000LL; static int usepair = 1, np2 = 0;
static long long *pstart; static uint32_t (*pitem)[2];
static void buildpairs(int n) {
  long long tot = (long long)n * (n - 1) / 2, nb = 1LL << GB2;
  pstart = calloc(nb + 1, sizeof(long long)); pitem = malloc(tot * sizeof *pitem);
  for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) pstart[(((tv[a][0] ^ tv[b][0]) & GM2) >> 1) + 1]++;
  for (long long s = 0; s < nb; s++) pstart[s + 1] += pstart[s];
  long long *fill = malloc(nb * sizeof(long long)); memcpy(fill, pstart, nb * sizeof(long long));
  for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) { long long s = ((tv[a][0] ^ tv[b][0]) & GM2) >> 1; pitem[fill[s]][0] = a; pitem[fill[s]][1] = b; fill[s]++; }
  free(fill); np2 = n;
}

/* choose r more tail primes with index >= s, reciprocal sum > need, sum of V (masked) = tg */
static void tail(int r, int s, double need, const uint64_t *tg, const uint64_t *m, int sigok) {
  int d = j - r;
  if (r == 1) {
    int lim = tcount(need);                      /* tail indices < lim have 1/t > need */
    if (lim <= s) return;
    nsets += lim - s;
    if (countonly) return;
    if (sigok & 1) {
      uint64_t key = (tg[0] & GM) >> 1;
      for (int q = bstart[key]; q < bstart[key + 1]; q++) {
        int e = bitem[q]; if (e < s) continue; if (e >= lim) break;
        if (eqm(tv[e], tg, m)) { tt[d] = e; hit(); }
      }
    } else {
      nfallback++;
      for (int e = s; e < lim; e++) if (eqm(tv[e], tg, m)) { tt[d] = e; hit(); }
    }
    return;
  }
  if (r == 2 && usepair && (sigok & 2) && np2 == nt && !countonly) {
    /* pair table: scan the bucket of sig(tg) when it is shorter than the loop over the smaller prime */
    uint64_t key = (tg[0] & GM2) >> 1;
    long long q0 = pstart[key], q1 = pstart[key + 1];
    int arange = need <= 0 ? nt - s : tlim(s, need / 2) - s;       /* a < b needs 2/a > need */
    if (q1 - q0 < arange) {
      if (need <= 0) nsets += (unsigned __int128)(nt - s) * (nt - s - 1) / 2;
      else nuncounted++;
      npairpath++;
      for (long long q = q0; q < q1; q++) {
        int a = pitem[q][0], b = pitem[q][1]; uint64_t x[NW];
        if (a < s) continue;
        if (need > 0 && tinv[a] + tinv[b] <= need) continue;
        for (int w = 0; w < nwa; w++) x[w] = tv[a][w] ^ tv[b][w];
        if (eqm(x, tg, m)) { tt[d] = a; tt[d + 1] = b; hit(); }
      }
      return;
    }
  }
  uint64_t t2[NW];
  for (int t = s; t <= nt - r; t++) {
    if (need > 0 && tpre[t + r] - tpre[t] <= need) break;   /* t and the next r-1 primes */
    tt[d] = t;
    for (int w = 0; w < nwa; w++) t2[w] = tg[w] ^ (tv[t][w] & m[w]);
    tail(r - 1, t + 1, need - tinv[t], t2, m, sigok);
  }
}

static void dfs(int d, int i, double mass, const uint64_t *acc, const uint64_t *msk) {
  nodes++;
  if (d == c) {
    double need = TH - EPS - mass;
    if (tailmax[j] <= need) return;
    ncores++;
    uint64_t tg[NW];
    for (int w = 0; w < nwa; w++) tg[w] = acc[w] & msk[w];
    tail(j, 0, need, tg, msk, ((msk[0] & GM) == GM) | (((msk[0] & GM2) == GM2) << 1));
    return;
  }
  int r = c - d; uint64_t a2[NW], m2[NW];
  if (r == 1 && j == 1 && !countonly && (msk[0] & GM) == GM && d != sdepth) {
    /* fast path for one tail prime: last core element x and the tail prime by one bucket lookup */
    for (int x = i; x < na; x++) {
      double need = TH - EPS - mass - ainv[x];
      if (tailmax[1] <= need) break;                  /* need grows with x */
      nodes++; ncores++;
      int lim = tcount(need); nsets += lim;
      uint64_t tg[NW], mm[NW] = {0};
      for (int w = 0; w < nwa; w++) { mm[w] = msk[w]; }
      mm[x >> 6] |= 1ULL << (x & 63);
      for (int w = 0; w < nwa; w++) tg[w] = (acc[w] ^ AL[x][w]) & mm[w];
      uint64_t key = (tg[0] & GM) >> 1;
      for (int q = bstart[key]; q < bstart[key + 1]; q++) {
        int e = bitem[q]; if (e >= lim) break;
        if (eqm(tv[e], tg, mm)) { cur[d] = x; tt[0] = e; hit(); }
      }
    }
    return;
  }
  for (int x = i; x <= na - r; x++) {
    if (mass + apre[x + r] - apre[x] + tailmax[j] <= TH - EPS) break;
    if (d == sdepth && (shardctr++ % nshard) != shard) continue;
    cur[d] = x;
    for (int w = 0; w < nwa; w++) { a2[w] = acc[w] ^ AL[x][w]; m2[w] = msk[w]; }
    if (ap[x] != 2) m2[x >> 6] |= 1ULL << (x & 63);
    dfs(d + 1, x + 1, mass + ainv[x], a2, m2);
  }
}

static void pr128(unsigned __int128 v) { char b[64]; int n = 0; do { b[n++] = '0' + (int)(v % 10); v /= 10; } while (v); while (n) putchar(b[--n]); }

int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage: coretail k X0 B j [count]\n"); return 1; }
  k = atoi(argv[1]); X0 = atol(argv[2]); B = atol(argv[3]); j = atoi(argv[4]); c = k - j;
  countonly = argc > 5 && !strcmp(argv[5], "count");
  if (getenv("THRESH")) TH = atof(getenv("THRESH"));
  if (getenv("GB")) GB = atoi(getenv("GB"));
  if (getenv("PAIR")) usepair = atoi(getenv("PAIR"));
  if (getenv("PAIRMAX")) PAIRMAX = atoll(getenv("PAIRMAX"));
  if (getenv("NSHARD")) { nshard = atoi(getenv("NSHARD")); shard = atoi(getenv("SHARD")); }
  sdepth = getenv("SDEPTH") ? atoi(getenv("SDEPTH")) : (c > 8 ? c - 8 : 0);
  if (j < 1 || j > 15 || c < 1) { fprintf(stderr, "bad j\n"); return 1; }
  char *sv = calloc(B + 1, 1); long ntcap = 1024; tp = malloc(ntcap * sizeof(int));
  for (long i = 2; i <= B; i++) if (!sv[i]) {
    if (i <= X0) { if (na == MAXA) { fprintf(stderr, "X0 too big\n"); return 1; } ap[na++] = i; }
    else { if (nt == ntcap) { ntcap *= 2; tp = realloc(tp, ntcap * sizeof(int)); } tp[nt++] = i; }
    if (i <= B / i) for (long q = i * i; q <= B; q += i) sv[q] = 1;
  }
  cntle = malloc((B + 1) * sizeof(int));
  { int q = 0; for (long x = 0; x <= B; x++) { if (q < nt && tp[q] == x) q++; cntle[x] = q; } }
  free(sv);
  nwa = (na + 63) / 64;
  if (nwa > NW) { fprintf(stderr, "X0 too big for NW\n"); return 1; }
  for (int i = 0; i < na; i++) { ainv[i] = 1.0 / ap[i]; apre[i + 1] = apre[i] + ainv[i]; }
  if (!getenv("GB")) GB = -1;                       /* adaptive, set once tailmax is known */
  for (int x = 0; x < na; x++) for (int i = 0; i < na; i++)
    if (i != x && ap[i] != 2 && legendre(ap[x], ap[i]) == -1) AL[x][i >> 6] |= 1ULL << (i & 63);
  tinv = malloc((nt + 1) * sizeof(double)); tpre = calloc(nt + 1, sizeof(double)); tv = calloc(nt + 1, sizeof *tv);
  for (int t = 0; t < nt; t++) {
    tinv[t] = 1.0 / tp[t]; tpre[t + 1] = tpre[t] + tinv[t];
    for (int i = 1; i < na; i++) if (legendre(tp[t], ap[i]) == -1) tv[t][i >> 6] |= 1ULL << (i & 63);
  }
  for (int a = 0; a <= j; a++) tailmax[a] = a <= nt ? tpre[a] : 0;
  if (j > nt) { printf("DONE k %d X0 %ld B %ld j %d: fewer than j tail primes\n", k, X0, B, j); return 0; }
  if (GB < 0) {             /* p_i is forced if the best core without it is too light */
    GB = 0;
    while (GB + 1 < na && GB + 1 < c && apre[c + 1] - ainv[GB + 1] + tailmax[j] <= TH - EPS) GB++;
    if (GB > 24) GB = 24;
    if (GB < 1) GB = 1;
  }
  if (GB + 1 > na) GB = na - 1;
  GM = ((1ULL << GB) - 1) << 1;
  GB2 = getenv("GB2") ? atoi(getenv("GB2")) : (GB > 25 ? GB : 25);
  if (GB2 + 1 > na) GB2 = na - 1;
  if (GB2 > 30) GB2 = 30;
  GM2 = ((1ULL << GB2) - 1) << 1;
  long nb = 1L << GB; bstart = calloc(nb + 1, sizeof(int)); bitem = malloc((nt + 1) * sizeof(int));
  for (int t = 0; t < nt; t++) bstart[((tv[t][0] & GM) >> 1) + 1]++;
  for (long s = 0; s < nb; s++) bstart[s + 1] += bstart[s];
  int *fill = malloc(nb * sizeof(int)); memcpy(fill, bstart, nb * sizeof(int));
  for (int t = 0; t < nt; t++) { long s = (tv[t][0] & GM) >> 1; bitem[fill[s]++] = t; }   /* ascending t */
  free(fill);
  if (usepair && j >= 2 && !countonly && (long long)nt * (nt - 1) / 2 <= PAIRMAX) buildpairs(nt);
  uint64_t acc[NW] = {0}, msk[NW] = {0};
  dfs(0, 0, 0.0, acc, msk);
  printf("DONE k %d X0 %ld B %ld j %d shard %d/%d cores %lld sets ", k, X0, B, j, shard, nshard, ncores);
  pr128(nsets);
  printf(" Lcore %lld L-survivors %lld fallback %lld nodes %lld pairtable %d pairpath %lld uncounted %lld GB %d GB2 %d\n", nlcore, nsurv, nfallback, nodes, np2 == nt && np2 > 0, npairpath, nuncounted, GB, GB2);
  return 0;
}
