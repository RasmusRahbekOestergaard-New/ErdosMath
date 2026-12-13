/* Erdos 307: exhaustive search over sets S of exactly k primes, all <= X, with sum 1/p > 2.
 *
 * Necessary condition (L): for every odd p in S, prod_{t in S, t != p} t is a quadratic residue mod p.
 * (Reason: with M = prod S, N = num S, both N + 2M and N - 2M must be squares, and both are
 *  congruent to prod_{t != p} t, which is nonzero, mod p.)
 * With bit vectors L[t] (bit i set iff (t | p_i) = -1, p_i odd, i.e. index of an odd prime), (L) says:
 *     (sum over t in S of L[t]) AND mask(S) = 0,   where L[t] has bit t clear.
 * The sets are enumerated depth-first in increasing order, with mass pruning (doubles, conservative
 * by EPS; the exact test is done on survivors in Python).  At the last element the condition is
 * checked for every candidate y in O(words).  Every set passing (L) is printed as "SURV p1 ... pk";
 * check_bounded.py then applies the exact square test.
 *
 * Usage: bounded k X [count]       (count: only count the sets with sum > 2 - EPS, no (L))
 *        bounded k X test < sets   (print the (L) verdict for each set, for testing)
 * Sharding: env SHARD=i NSHARD=n, round robin over the nodes at depth SDEPTH (default k - 8); the
 * DFS order above that depth does not depend on the shard, so the shards partition the sets.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define MAXP 4096
#define W 64                                 /* words of 64 bits: up to 4096 primes */
static int np, k, nw;
static long X;
static int pr[MAXP];
static double inv[MAXP], pre[MAXP + 1];      /* pre[i] = sum_{j<i} 1/p_j */
static uint64_t L[MAXP][W];
static const double EPS = 1e-12;
static double TH = 2.0;                      /* threshold; env THRESH overrides it, for testing only */
static long long nsets = 0, nsurv = 0, nodes = 0;
static int cur[128];
static int countonly = 0, shard = 0, nshard = 1, sdepth = 1;
static long long shardctr = 0;

static long legendre(long a, long p) {
  a %= p; if (a < 0) a += p; if (a == 0) return 0;
  long r = 1, b = a, e = (p - 1) / 2;
  while (e) { if (e & 1) r = r * b % p; b = b * b % p; e >>= 1; }
  return r == 1 ? 1 : -1;
}


static inline int jlim(int i, double c) {              /* first index >= i with 1/p <= c, i.e. p >= 1/c */
  if (c <= 0) return np;
  double ymax = 1.0 / c; int lo = i, hi = np;
  while (lo < hi) { int md = (lo + hi) / 2; if (pr[md] < ymax) lo = md + 1; else hi = md; }
  return lo;
}
static int usejoin = 1;
static int *htab, *hnext, hcap = 0; static uint64_t *hkey;   /* hash join buffers */
static inline uint64_t fp(const uint64_t *v, const uint64_t *msk) {
  uint64_t h = 0x9E3779B97F4A7C15ULL;
  for (int w = 0; w < nw; w++) { h ^= (v[w] & msk[w]) + 0x632BE59BD9B4E019ULL + (h << 6) + (h >> 2); h *= 0xBF58476D1CE4E5B9ULL; }
  return h ^ (h >> 31);
}
/* last two elements y1 < y2 (indices >= i) by a hash join on the masked Legendre vectors */
static void last_two(int d, int i, double m, const uint64_t *acc, const uint64_t *msk) {
  double c = TH - EPS - m;
  int jmax = jlim(i + 1, c - inv[i]);                  /* y2 range for the smallest y1 */
  if (jmax <= i + 1) return;
  long long cnt = 0; int y1end = i;
  for (int y1 = i; y1 < np - 1; y1++) { int j = jlim(y1 + 1, c - inv[y1]); if (j <= y1 + 1) break; cnt += j - y1 - 1; y1end = y1 + 1; }
  nsets += cnt;
  if (countonly || cnt == 0) return;
  int nr = jmax - i, cap = 1; while (cap < 2 * nr) cap <<= 1;
  if (cap > hcap) { free(htab); free(hnext); free(hkey); hcap = cap; htab = malloc(cap * sizeof(int)); hnext = malloc(np * sizeof(int)); hkey = malloc(np * sizeof(uint64_t)); }
  for (int b = 0; b < cap; b++) htab[b] = -1;
  for (int y = i + 1; y < jmax; y++) { uint64_t h = fp(L[y], msk); hkey[y] = h; int b = h & (cap - 1); hnext[y] = htab[b]; htab[b] = y; }
  uint64_t t[W], want[W];
  for (int w = 0; w < nw; w++) t[w] = acc[w] & msk[w];
  for (int y1 = i; y1 < y1end; y1++) {
    int j = jlim(y1 + 1, c - inv[y1]);
    for (int w = 0; w < nw; w++) want[w] = t[w] ^ (L[y1][w] & msk[w]);
    uint64_t h = fp(want, msk);
    for (int y2 = htab[h & (cap - 1)]; y2 >= 0; y2 = hnext[y2]) {
      if (y2 <= y1 || y2 >= j || hkey[y2] != h) continue;
      int ok = 1;
      for (int w = 0; w < nw; w++) if ((L[y2][w] & msk[w]) != want[w]) { ok = 0; break; }
      if (!ok) continue;
      /* conditions at y1 and y2 themselves */
      if (((acc[y1 >> 6] >> (y1 & 63)) ^ (L[y2][y1 >> 6] >> (y1 & 63))) & 1 && pr[y1] != 2) continue;
      if (((acc[y2 >> 6] >> (y2 & 63)) ^ (L[y1][y2 >> 6] >> (y2 & 63))) & 1) continue;
      nsurv++;
      printf("SURV"); for (int q = 0; q < d; q++) printf(" %d", pr[cur[q]]); printf(" %d %d\n", pr[y1], pr[y2]); fflush(stdout);
    }
  }
}

/* acc = sum of L over chosen, msk = mask of chosen odd primes */
static void dfs(int d, int i, double m, const uint64_t *acc, const uint64_t *msk) {
  nodes++;
  int r = k - d;                                        /* elements still to choose */
  if (r == 2 && usejoin && d >= 1) { last_two(d, i, m, acc, msk); return; }
  if (r == 1) {
    /* y with m + 1/y > 2 - EPS: y < 1/(2 - EPS - m) */
    double lim = TH - EPS - m;
    int j;
    if (lim <= 0) j = np;
    else { double ymax = 1.0 / lim; int lo = i, hi = np; while (lo < hi) { int md = (lo + hi) / 2; if (pr[md] < ymax) lo = md + 1; else hi = md; } j = lo; }
    if (j <= i) return;
    nsets += j - i;
    if (countonly) return;
    /* target: (acc & msk) must equal (L[y] & msk), and bit y of acc must be 0 */
    uint64_t t[W]; int hw = 0;
    for (int w = 0; w < nw; w++) { t[w] = acc[w] & msk[w]; }
    for (int y = i; y < j; y++) {
      if (acc[y >> 6] >> (y & 63) & 1) continue;
      int ok = 1;
      for (int w = 0; w < nw; w++) if ((L[y][w] & msk[w]) != t[w]) { ok = 0; break; }
      if (!ok) continue;
      nsurv++;
      printf("SURV"); for (int q = 0; q < d; q++) printf(" %d", pr[cur[q]]); printf(" %d\n", pr[y]); fflush(stdout);
    }
    (void)hw;
    return;
  }
  uint64_t a2[W], m2[W];
  for (int x = i; x <= np - r; x++) {
    /* best completion: x and the next r-1 primes */
    if (m + pre[x + r] - pre[x] <= TH - EPS) break;    /* later x only smaller */
    if (d == sdepth && (shardctr++ % nshard) != shard) continue;
    cur[d] = x;
    for (int w = 0; w < nw; w++) { a2[w] = acc[w] ^ L[x][w]; m2[w] = msk[w]; }
    if (pr[x] != 2) m2[x >> 6] |= 1ULL << (x & 63);
    dfs(d + 1, x + 1, m + inv[x], a2, m2);
  }
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: bounded k X [count|test]\n"); return 1; }
  k = atoi(argv[1]); X = atol(argv[2]);
  int test = argc > 3 && !strcmp(argv[3], "test");
  countonly = argc > 3 && !strcmp(argv[3], "count");
  if (getenv("NOJOIN")) usejoin = 0;
  if (getenv("THRESH")) TH = atof(getenv("THRESH"));
  if (getenv("NSHARD")) { nshard = atoi(getenv("NSHARD")); shard = atoi(getenv("SHARD")); }
  sdepth = getenv("SDEPTH") ? atoi(getenv("SDEPTH")) : k - 8;   /* shard round robin over nodes at this depth */
  char *sv = calloc(X + 1, 1);
  for (long i = 2; i <= X; i++) if (!sv[i]) { if (np == MAXP) { fprintf(stderr, "too many primes\n"); return 1; } pr[np++] = i; for (long j = i * i; j <= X; j += i) sv[j] = 1; }
  nw = (np + 63) / 64;
  for (int i = 0; i < np; i++) { inv[i] = 1.0 / pr[i]; pre[i + 1] = pre[i] + inv[i]; }
  for (int t = 0; t < np; t++) for (int i = 0; i < np; i++)
    if (i != t && pr[i] != 2 && legendre(pr[t], pr[i]) == -1) L[t][i >> 6] |= 1ULL << (i & 63);
  if (test) {                                           /* read sets, print 1 if (L) holds */
    int buf[128], c;
    while (1) {
      int n = 0, v;
      if (scanf("%d", &c) != 1) break;
      for (int q = 0; q < c; q++) { if (scanf("%d", &v) != 1) return 1; buf[n++] = v; }
      uint64_t acc[W] = {0}, msk[W] = {0};
      for (int q = 0; q < n; q++) {
        int x = -1; for (int i = 0; i < np; i++) if (pr[i] == buf[q]) x = i;
        if (x < 0) { fprintf(stderr, "not a prime <= X: %d\n", buf[q]); return 1; }
        for (int w = 0; w < nw; w++) acc[w] ^= L[x][w];
        if (pr[x] != 2) msk[x >> 6] |= 1ULL << (x & 63);
      }
      int ok = 1; for (int w = 0; w < nw; w++) if (acc[w] & msk[w]) ok = 0;
      printf("%d\n", ok);
    }
    return 0;
  }
  uint64_t acc[W] = {0}, msk[W] = {0};
  dfs(0, 0, 0.0, acc, msk);
  printf("DONE k %d X %ld primes %d shard %d/%d sets %lld L-survivors %lld nodes %lld\n", k, X, np, shard, nshard, nsets, nsurv, nodes);
  return 0;
}
