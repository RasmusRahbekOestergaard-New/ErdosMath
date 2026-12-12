/* Erdos Problem 307: the case |P u Q| = 60.
 *
 * Write S = R u {r}, r = max S, R = the 59 smaller primes.  A solution needs
 * sum_S 1/s > 2 and the square test: with M = prod S, N = sum_S M/s, both N + 2M and
 * N - 2M are perfect squares.  With M' = prod R, N' = sum_R M'/p:
 *     N + 2M = r (N' + 2M') + M',     N - 2M = r (N' - 2M') + M'.
 *
 * Case 1 (mode 1): sum_R 1/p <= 2.  Then r < 1/(2 - sum_R): finite.  We enumerate every
 *   59-set R of primes < 1700 with sum_R + 1/nextprime(max R) > 2 - EPS (a superset of the
 *   sets that matter: 58 smallest primes sum to 1.99874, so max R < 1588) and every prime r in
 *   (max R, 1/(2 - sum_R - EPS)].
 * Case 2 (mode 2): sum_R 1/p > 2 - EPS (contains the 49,961 sets with sum > 2, all < 797).
 *   Here r is unbounded; we test every prime r in (max R, B2].
 *
 * Filter: n square => n is a square mod m.  Stage 1 uses 18 moduli <= 64 (bitmasks), stage 2
 * uses the primes 67..997.  Survivors are printed and checked exactly (check_survivors.py).
 * Floating point is only used with margin EPS = 1e-9 to enlarge the enumeration.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#define EPS 1e-9
typedef unsigned __int128 u128;

static const int SM[18] = {64, 27, 25, 49, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61};
static uint8_t sqtab[1000][1000];          /* sqtab[m][x] = x is a square mod m */
static int L[400], nL;                     /* primes < 1700 */
static int S2[200], nS2;                   /* stage-2 primes 67..997 */

static uint32_t *pr; static long npr;      /* primes up to RLIM */
static long RLIM;

static void sieve(long n) {
  uint8_t *c = calloc(n + 1, 1);
  npr = 0; pr = malloc(sizeof(uint32_t) * (n / 10 + 1000));
  for (long i = 2; i <= n; i++) if (!c[i]) { pr[npr++] = i; for (long j = i * i; j <= n; j += i) c[j] = 1; }
  free(c);
}
static long first_idx_gt(long x) {        /* first index with pr[i] > x */
  long lo = 0, hi = npr;
  while (lo < hi) { long mid = (lo + hi) / 2; if (pr[mid] <= x) lo = mid + 1; else hi = mid; }
  return lo;
}

/* residues of M', N' modulo a modulus m, from the explicit set */
static void res_of(const int *R, int k, int m, long *Mm, long *Nm) {
  long M = 1 % m, N = 0;
  for (int i = 0; i < k; i++) { N = (N * R[i] + M) % m; M = M * R[i] % m; }
  *Mm = M; *Nm = N;
}
static int stage2(const int *R, int k, long r) {
  for (int j = 0; j < nS2; j++) {
    int m = S2[j]; long Mm, Nm; res_of(R, k, m, &Mm, &Nm);
    long a = (Nm + 2 * Mm) % m, b = ((Nm - 2 * Mm) % m + 2 * m) % m, rm = r % m;
    if (!sqtab[m][(rm * a + Mm) % m] || !sqtab[m][(rm * b + Mm) % m]) return 0;
  }
  return 1;
}
static void masks_of(const int *R, int k, uint64_t *mask) {
  for (int j = 0; j < 18; j++) {
    int m = SM[j]; long Mm, Nm; res_of(R, k, m, &Mm, &Nm);
    long a = (Nm + 2 * Mm) % m, b = ((Nm - 2 * Mm) % m + 2 * m) % m;
    uint64_t w = 0;
    for (int x = 0; x < m; x++)
      if (sqtab[m][(x * a + Mm) % m] && sqtab[m][(x * b + Mm) % m]) w |= 1ULL << x;
    mask[j] = w;
  }
}
static void print_sol(const char *tag, const int *R, int k, long r) {
  printf("%s %ld", tag, r); for (int i = 0; i < k; i++) printf(" %d", R[i]); printf("\n"); fflush(stdout);
}

/* ---------------- mode 1 / collection of case-2 bases ---------------- */
static int mode; static long B2;
static int chosen[64];
static long leaves1 = 0, pairs1 = 0, surv1 = 0, near = 0;
typedef struct { int R[59]; int last; uint64_t mask[18]; } Base;
static Base *bases; static long nbases = 0, capb = 0;

static void leaf(double s) {
  int last = chosen[58];
  if (s > 2 - EPS) {                       /* case 2 base (sum >= 2 - EPS) */
    if (s <= 2 + EPS) { near++; print_sol("NEAR", chosen, 59, 0); }
    if (mode == 2) {
      if (nbases == capb) { capb = capb ? 2 * capb : 1024; bases = realloc(bases, capb * sizeof(Base)); }
      memcpy(bases[nbases].R, chosen, sizeof(int) * 59); bases[nbases].last = last;
      masks_of(chosen, 59, bases[nbases].mask); nbases++;
    }
    return;
  }
  if (mode != 1) return;
  long i0 = first_idx_gt(last);
  if (i0 >= npr) { fprintf(stderr, "prime table too small\n"); exit(1); }
  if (s + 1.0 / pr[i0] <= 2 - EPS) return;
  leaves1++;
  double rmaxd = 1.0 / (2 - s - EPS);
  if (rmaxd >= (double)RLIM) { fprintf(stderr, "RLIM too small: %g\n", rmaxd); exit(1); }
  long rmax = (long)rmaxd;
  uint64_t mask[18]; masks_of(chosen, 59, mask);
  for (long i = i0; i < npr && pr[i] <= rmax; i++) {
    long r = pr[i]; pairs1++;
    int ok = 1;
    for (int j = 0; j < 18; j++) if (!((mask[j] >> (r % SM[j])) & 1)) { ok = 0; break; }
    if (ok) { surv1++; if (stage2(chosen, 59, r)) print_sol("SURVIVOR", chosen, 59, r); }
  }
}
static void dfs(int i, int k, double s) {   /* k = picks of R still to make; then r */
  if (k == 0) { leaf(s); return; }
  for (; i < nL; i++) {
    double p = L[i];
    if (s + (k + 1) / p <= 2 - EPS) return;  /* remaining k picks and r are all >= p */
    chosen[59 - k] = L[i];
    dfs(i + 1, k - 1, s + 1.0 / p);
  }
}

/* ---------------- mode 4: bases from a file, r in (LO, HI], segmented ---------------- */
static int run_mode4(const char *file, long LO, long HI, int part, int nparts) {
  FILE *f = fopen(file, "r"); if (!f) { perror(file); return 1; }
  int R[59];
  while (1) {
    int got = 0; for (int i = 0; i < 59; i++) if (fscanf(f, "%d", &R[i]) == 1) got++;
    if (got < 59) break;
    if (nbases == capb) { capb = capb ? 2 * capb : 1024; bases = realloc(bases, capb * sizeof(Base)); }
    memcpy(bases[nbases].R, R, sizeof R); bases[nbases].last = R[58];
    masks_of(R, 59, bases[nbases].mask); nbases++;
  }
  fclose(f);
  long sq = (long)sqrt((double)HI) + 2;
  sieve(sq);                                   /* base primes for the segmented sieve */
  uint32_t *bp = pr; long nbp = npr;
  const long SEG = 1L << 26;
  uint8_t *comp = malloc(SEG);
  uint32_t *seg = malloc(sizeof(uint32_t) * SEG / 4);
  static uint8_t rm[8192][18];
  long cnt = 0, s1 = 0;
  for (long sidx = part; LO + sidx * SEG < HI; sidx += nparts) {
    long a = LO + sidx * SEG + 1, b = a + SEG - 1; if (b > HI) b = HI;   /* segment [a, b] */
    memset(comp, 0, b - a + 1);
    for (long i = 0; i < nbp; i++) {
      long p = bp[i]; if (p * p > b) break;
      long st = (a + p - 1) / p * p; if (st < p * p) st = p * p;
      for (long j = st; j <= b; j += p) comp[j - a] = 1;
    }
    long ns = 0;
    for (long x = a; x <= b; x++) if (x >= 2 && !comp[x - a]) seg[ns++] = (uint32_t)(x - a);
    for (long blo = 0; blo < ns; blo += 8192) {
      long bhi = blo + 8192 < ns ? blo + 8192 : ns;
      for (long i = blo; i < bhi; i++) { long r = a + seg[i]; for (int j = 0; j < 18; j++) rm[i - blo][j] = r % SM[j]; }
      for (long bb = 0; bb < nbases; bb++) {
        uint64_t mk[18]; memcpy(mk, bases[bb].mask, sizeof mk);
        for (long i = blo; i < bhi; i++) {
          long r = a + seg[i]; if (r <= bases[bb].last) continue;
          cnt++;
          const uint8_t *q = rm[i - blo];
          if (!((mk[0] >> q[0]) & 1) || !((mk[1] >> q[1]) & 1) || !((mk[2] >> q[2]) & 1)) continue;
          int j = 3; while (j < 18 && ((mk[j] >> q[j]) & 1)) j++;
          if (j == 18) { s1++; if (stage2(bases[bb].R, 59, r)) print_sol("SURVIVOR", bases[bb].R, 59, r); }
        }
      }
    }
  }
  printf("MODE4 part %d/%d r in (%ld, %ld] bases %ld pairs %ld stage1-survivors %ld\n", part, nparts, LO, HI, nbases, cnt, s1);
  return 0;
}

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: sixty 1 | sixty 2 B2 [part nparts]\n"); return 1; }
  mode = atoi(argv[1]);
  if (mode == 4) {
    for (int m = 2; m < 1000; m++) for (long x = 0; x < m; x++) sqtab[m][x * x % m] = 1;
    for (int p = 67; p < 1000; p++) { int ip = 1; for (int d = 2; d * d <= p; d++) if (p % d == 0) ip = 0; if (ip) S2[nS2++] = p; }
    if (argc < 7) { fprintf(stderr, "usage: sixty 4 basefile LO HI part nparts\n"); return 1; }
    return run_mode4(argv[2], atol(argv[3]), atol(argv[4]), atoi(argv[5]), atoi(argv[6]));
  }
  if (mode == 3) {
    for (int m = 2; m < 1000; m++) for (long x = 0; x < m; x++) sqtab[m][x * x % m] = 1;
    for (int p = 67; p < 1000; p++) { int ip = 1; for (int d = 2; d * d <= p; d++) if (p % d == 0) ip = 0; if (ip) S2[nS2++] = p; }
    long r; int R[59];
    while (scanf("%ld", &r) == 1) {
      for (int i = 0; i < 59; i++) if (scanf("%d", &R[i]) != 1) return 1;
      uint64_t mask[18]; masks_of(R, 59, mask);
      int ok = 1; for (int j = 0; j < 18; j++) if (!((mask[j] >> (r % SM[j])) & 1)) { ok = 0; break; }
      printf("%d %d\n", ok, ok ? stage2(R, 59, r) : 0);
    }
    return 0;
  }
  B2 = argc > 2 ? atol(argv[2]) : 0;
  int part = argc > 4 ? atoi(argv[3]) : 0, nparts = argc > 4 ? atoi(argv[4]) : 1;
  for (int m = 2; m < 1000; m++) for (long x = 0; x < m; x++) sqtab[m][x * x % m] = 1;
  RLIM = mode == 1 ? 130000000L : B2 + 10;
  sieve(RLIM);
  for (long i = 0; i < npr && pr[i] < 1700; i++) L[nL++] = pr[i];
  for (long i = 0; i < npr && pr[i] < 1000; i++) if (pr[i] >= 67) S2[nS2++] = pr[i];
  dfs(0, 59, 0.0);
  if (mode == 1) {
    printf("CASE1 R-sets %ld pairs %ld stage1-survivors %ld near-2 %ld\n", leaves1, pairs1, surv1, near);
    return 0;
  }
  /* mode 2: every base, every prime r in (last, B2]; this process takes r-indices = part mod nparts
     in blocks of 4096 */
  fprintf(stderr, "case-2 bases: %ld\n", nbases);
  long cnt = 0, s1 = 0;
  const long BLK = 8192;
  static uint8_t rm[8192][18];
  for (long blk = part; blk * BLK < npr; blk += nparts) {
    long lo = blk * BLK, hi = lo + BLK < npr ? lo + BLK : npr;
    while (hi > lo && pr[hi - 1] > B2) hi--;
    if (hi <= lo) break;
    for (long i = lo; i < hi; i++) for (int j = 0; j < 18; j++) rm[i - lo][j] = pr[i] % SM[j];
    for (long b = 0; b < nbases; b++) {
      uint64_t mk[18]; memcpy(mk, bases[b].mask, sizeof mk);
      long i = lo; while (i < hi && pr[i] <= (uint32_t)bases[b].last) i++;
      cnt += hi - i;
      for (; i < hi; i++) {
        const uint8_t *q = rm[i - lo];
        if (!((mk[0] >> q[0]) & 1) || !((mk[1] >> q[1]) & 1) || !((mk[2] >> q[2]) & 1)) continue;
        int j = 3; while (j < 18 && ((mk[j] >> q[j]) & 1)) j++;
        if (j == 18) { s1++; if (stage2(bases[b].R, 59, pr[i])) print_sol("SURVIVOR", bases[b].R, 59, pr[i]); }
      }
    }
  }
  printf("CASE2 part %d/%d B2 %ld bases %ld pairs %ld stage1-survivors %ld\n", part, nparts, B2, nbases, cnt, s1);
  return 0;
}
