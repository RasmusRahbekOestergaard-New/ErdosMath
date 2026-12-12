/* Erdos 307, level 60, Case 2, large-r regime ("Stage A"), chunked version of mitm.c.
 *
 * Input lines: n lo hi p1 ... pn   (n <= 60).  Lists every subset T of R = {p1..pn} with
 * lo < sum_T 1/p < hi, and tests the identity  num P * num Q' = Y' (X - Y')  (X = prod P,
 * Y' = prod Q', Q' = R - P) for P = T and P = R - T, modulo two primes near 2^61, in the
 * inverse-free forms (M = prod R, NR = num R, for T: TX = prod T, TN = num T):
 *     P = T:      TN (NR TX - TN M) == M (TX^2 - M)
 *     P = R - T:  (NR TX - TN M) TN == (M - TX^2) TX^2
 * (from NR = TN * prod(R-T) + TX * num(R-T) and TX * prod(R-T) = M).
 *
 * Enumeration: R is split into quarters G1..G4, each sorted by sum.  Sums a in G1+G2 are produced
 * chunk by chunk in increasing order (per-row pointers into G2), and for each chunk every b in
 * G3+G4 with lo - a1 < b < hi - a0 is produced (binary search per row of G3), in slices of at most
 * about 2^25 elements so that memory stays bounded for wide windows.  Both chunks are
 * G3+G4 with lo - a1 < b < hi - a0 is produced (binary search per row of G3).  Both chunks are
 * radix-sorted and matched with two pointers.  Every pair (a, b) with lo < a + b < hi is found in
 * the chunk containing a.  Sums are doubles (error < 1.3e-14 for 60 terms); the caller widens the
 * window by 1e-13, and sort keys have resolution 2^-50.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef unsigned __int128 u128;
static const uint64_t MOD[2] = {2305843009213693951ULL, 2305843009213693921ULL};
static inline uint64_t mulm(uint64_t a, uint64_t b, uint64_t m) { return (u128)a * b % m; }
static inline uint64_t subm(uint64_t a, uint64_t b, uint64_t m) { return a >= b ? a - b : a + m - b; }

typedef struct { double s; uint32_t m; uint64_t X[2], N[2]; } Q;    /* subset of a quarter */
static int cmpq(const void *a, const void *b) { double x = ((Q*)a)->s, y = ((Q*)b)->s; return (x > y) - (x < y); }
static Q *build(const int *pr, int n, long *cnt) {
  long sz = 1L << n; Q *e = malloc(sz * sizeof(Q));
  for (long m = 0; m < sz; m++) {
    double s = 0; uint64_t X[2] = {1, 1}, N[2] = {0, 0};
    for (int i = 0; i < n; i++) if (m >> i & 1) {
      s += 1.0 / pr[i];
      for (int k = 0; k < 2; k++) { N[k] = (mulm(N[k], pr[i], MOD[k]) + X[k]) % MOD[k]; X[k] = mulm(X[k], pr[i], MOD[k]); }
    }
    e[m].s = s; e[m].m = m; memcpy(e[m].X, X, sizeof X); memcpy(e[m].N, N, sizeof N);
  }
  qsort(e, sz, sizeof(Q), cmpq); *cnt = sz; return e;
}

typedef struct { uint64_t key; uint32_t i, j; } P2;               /* a pair-sum, key = s * 2^50 */
static const double SCALE = 1125899906842624.0;                    /* 2^50 */
static void rsort(P2 *a, P2 *tmp, long n) {                          /* LSD radix, 4 x 13 bits */
  for (int sh = 0; sh < 52; sh += 13) {
    long cnt[8193] = {0};
    for (long i = 0; i < n; i++) cnt[((a[i].key >> sh) & 8191) + 1]++;
    for (int b = 0; b < 8192; b++) cnt[b + 1] += cnt[b];
    for (long i = 0; i < n; i++) tmp[cnt[(a[i].key >> sh) & 8191]++] = a[i];
    memcpy(a, tmp, n * sizeof(P2));
  }
}
static long lbound(const Q *g, long n, double x) {                  /* first index with g.s > x */
  long lo = 0, hi = n; while (lo < hi) { long md = (lo + hi) / 2; if (g[md].s <= x) lo = md + 1; else hi = md; } return lo;
}
static inline void join(const Q *a, const Q *b, uint64_t *X, uint64_t *N) {
  for (int k = 0; k < 2; k++) { X[k] = mulm(a->X[k], b->X[k], MOD[k]); N[k] = (mulm(a->N[k], b->X[k], MOD[k]) + mulm(a->X[k], b->N[k], MOD[k])) % MOD[k]; }
}

int main(void) {
  char line[8192]; long base = 0;
  const long CH = 1L << 22;
  const long CHB = getenv("MITM_CHB") ? atol(getenv("MITM_CHB")) : 1L << 25;   /* env override for testing only */
  long capA = 4 * CH, capB = 2 * CHB, capT = 2 * CHB;
  long capA = 4 * CH, capB = 4 * CH, capT = 4 * CH;
  P2 *A = malloc(capA * sizeof(P2)), *B = malloc(capB * sizeof(P2)), *tmp = malloc(capT * sizeof(P2));
  while (fgets(line, sizeof line, stdin)) {
    double lo, hi; int pr[64], np, off, n;
    if (sscanf(line, "%d %lf %lf%n", &np, &lo, &hi, &n) != 3) continue;
    off = n;
    if (np < 4 || np > 60) return 1;
    for (int i = 0; i < np; i++) { if (sscanf(line + off, "%d%n", &pr[i], &n) != 1) return 1; off += n; }
    uint64_t M[2] = {1, 1}, NR[2] = {0, 0};
    for (int i = 0; i < np; i++) for (int k = 0; k < 2; k++) { NR[k] = (mulm(NR[k], pr[i], MOD[k]) + M[k]) % MOD[k]; M[k] = mulm(M[k], pr[i], MOD[k]); }
    int q1 = (np + 3) / 4, q2 = (np + 2) / 4, q3 = (np + 1) / 4, q4 = np / 4;
    int o2 = q1, o3 = q1 + q2, o4 = q1 + q2 + q3;
    long n1, n2, n3, n4;
    Q *G1 = build(pr, q1, &n1), *G2 = build(pr + o2, q2, &n2), *G3 = build(pr + o3, q3, &n3), *G4 = build(pr + o4, q4, &n4);
    double amin = G1[0].s + G2[0].s, amax = G1[n1 - 1].s + G2[n2 - 1].s;
    long nA = n1 * n2;
    double width = (amax - amin) * (double)CH / (double)nA;          /* ~CH elements per chunk on average */
    long *jp = calloc(n1, sizeof(long)), *lp = calloc(n3, sizeof(long));
    long *jp = calloc(n1, sizeof(long));
    long cand = 0, hits = 0, maxA = 0, maxB = 0;
    for (double a0 = amin; a0 <= amax; a0 += width) {
      double a1 = a0 + width; if (a1 > amax) a1 = amax + 1e-9;
      /* chunk of A: a0 <= a < a1, rows i of G1, columns from jp[i] */
      long na = 0;
      for (long i = 0; i < n1; i++) {
        long j = jp[i];
        while (j < n2 && G1[i].s + G2[j].s < a1) {
          if (na == capA) { capA *= 2; A = realloc(A, capA * sizeof(P2)); if (!A) { fprintf(stderr, "oom\n"); return 2; } }
          A[na].key = (uint64_t)((G1[i].s + G2[j].s) * SCALE); A[na].i = i; A[na].j = j; na++; j++;
        }
        jp[i] = j;
      }
      if (na == 0) continue;
      if (na > maxA) maxA = na;
      /* matching B: lo - a1 < b < hi - a0, produced in slices [bs, be) of at most ~CHB elements each
         (per-row pointers lp[k] into G4, so the slices partition the range exactly) */
      double blo = lo - a1, bhi = hi - a0;
      long nbtot = 0;
      for (long k = 0; k < n3; k++) {
        lp[k] = lbound(G4, n4, blo - G3[k].s);
        long l = lp[k]; while (l < n4 && G3[k].s + G4[l].s < bhi) l++;   /* row counts */
        nbtot += l - lp[k];
      }
      if (nbtot == 0) continue;
      if (na > capT) { capT = na; tmp = realloc(tmp, capT * sizeof(P2)); if (!tmp) { fprintf(stderr, "oom\n"); return 2; } }
      rsort(A, tmp, na);
      long nsl = (nbtot + CHB - 1) / CHB;
      double bstep = (bhi - blo) / nsl;
      for (long sl = 0; sl < nsl; sl++) {
        double be = sl == nsl - 1 ? bhi : blo + (sl + 1) * bstep;
        long nb = 0;
        for (long k = 0; k < n3; k++) {
          long l = lp[k];
          while (l < n4 && G3[k].s + G4[l].s < be) {
            if (nb == capB) { capB *= 2; B = realloc(B, capB * sizeof(P2)); if (!B) { fprintf(stderr, "oom\n"); return 2; } }
            B[nb].key = (uint64_t)((G3[k].s + G4[l].s) * SCALE); B[nb].i = k; B[nb].j = l; nb++; l++;
          }
          lp[k] = l;
        }
        if (nb == 0) continue;
        if (nb > maxB) maxB = nb;
        if (nb > capT) { capT = nb; tmp = realloc(tmp, capT * sizeof(P2)); if (!tmp) { fprintf(stderr, "oom\n"); return 2; } }
        rsort(B, tmp, nb);
        /* pairs with lo < a + b < hi; keys are floor(s * 2^50), so compare with 2 units of slack and
           let the exact double test decide */
        long p = nb;                                  /* B[p..] have key >= klo (scan from right) */
        for (long x = 0; x < na; x++) {
          double a = G1[A[x].i].s + G2[A[x].j].s;
          uint64_t klo = (lo - a) * SCALE > 2 ? (uint64_t)((lo - a) * SCALE) - 2 : 0;
          while (p > 0 && B[p - 1].key >= klo) p--;
          for (long y = p; y < nb; y++) {
            double b = G3[B[y].i].s + G4[B[y].j].s;
            if (b >= hi - a + 1e-15) break;
            if (a + b <= lo || a + b >= hi) continue;
            cand++;
            uint64_t aX[2], aN[2], bX[2], bN[2];
            join(&G1[A[x].i], &G2[A[x].j], aX, aN);
            join(&G3[B[y].i], &G4[B[y].j], bX, bN);
            uint64_t TX[2], TN[2];
            for (int k = 0; k < 2; k++) { uint64_t m = MOD[k]; TX[k] = mulm(aX[k], bX[k], m); TN[k] = (mulm(aN[k], bX[k], m) + mulm(aX[k], bN[k], m)) % m; }
            for (int side = 0; side < 2; side++) {
              int ok = 1;
              for (int k = 0; k < 2 && ok; k++) {
                uint64_t m = MOD[k];
                uint64_t L = subm(mulm(NR[k], TX[k], m), mulm(TN[k], M[k], m), m);   /* NR TX - TN M */
                uint64_t X2 = mulm(TX[k], TX[k], m);
                uint64_t lhs = mulm(TN[k], L, m);
                uint64_t rhs = side == 0 ? mulm(M[k], subm(X2, M[k], m), m) : mulm(subm(M[k], X2, m), X2, m);
                if (lhs != rhs) ok = 0;
              }
              uint64_t mask = (uint64_t)G1[A[x].i].m | (uint64_t)G2[A[x].j].m << o2 | (uint64_t)G3[B[y].i].m << o3 | (uint64_t)G4[B[y].j].m << o4;
              if (ok && mask != 0 && mask != ((1ULL << np) - 1)) { hits++; printf("HIT %ld %d %lu\n", base, side, mask); fflush(stdout); }
            }
      /* matching B: lo - a1 < b < hi - a0 */
      double blo = lo - a1, bhi = hi - a0;
      long nb = 0;
      for (long k = 0; k < n3; k++) {
        long l = lbound(G4, n4, blo - G3[k].s);
        while (l < n4 && G3[k].s + G4[l].s < bhi) {
          if (nb == capB) { capB *= 2; B = realloc(B, capB * sizeof(P2)); if (!B) { fprintf(stderr, "oom\n"); return 2; } }
          B[nb].key = (uint64_t)((G3[k].s + G4[l].s) * SCALE); B[nb].i = k; B[nb].j = l; nb++; l++;
        }
      }
      if (nb == 0) continue;
      if (nb > maxB) maxB = nb;
      long need = na > nb ? na : nb;
      if (need > capT) { capT = need; tmp = realloc(tmp, capT * sizeof(P2)); if (!tmp) { fprintf(stderr, "oom\n"); return 2; } }
      rsort(A, tmp, na); rsort(B, tmp, nb);
      /* pairs with lo < a + b < hi; keys are floor(s * 2^50), so compare with 2 units of slack and
         let the exact double test decide */
      long p = nb;                                    /* B[p..] have key > lo - a (scan from right) */
      for (long x = 0; x < na; x++) {
        double a = G1[A[x].i].s + G2[A[x].j].s;
        uint64_t klo = (lo - a) * SCALE > 2 ? (uint64_t)((lo - a) * SCALE) - 2 : 0;
        while (p > 0 && B[p - 1].key >= klo) p--;
        for (long y = p; y < nb; y++) {
          double b = G3[B[y].i].s + G4[B[y].j].s;
          if (b >= hi - a + 1e-15) break;
          if (a + b <= lo || a + b >= hi) continue;
          cand++;
          uint64_t aX[2], aN[2], bX[2], bN[2];
          join(&G1[A[x].i], &G2[A[x].j], aX, aN);
          join(&G3[B[y].i], &G4[B[y].j], bX, bN);
          uint64_t TX[2], TN[2];
          for (int k = 0; k < 2; k++) { uint64_t m = MOD[k]; TX[k] = mulm(aX[k], bX[k], m); TN[k] = (mulm(aN[k], bX[k], m) + mulm(aX[k], bN[k], m)) % m; }
          for (int side = 0; side < 2; side++) {
            int ok = 1;
            for (int k = 0; k < 2 && ok; k++) {
              uint64_t m = MOD[k];
              uint64_t L = subm(mulm(NR[k], TX[k], m), mulm(TN[k], M[k], m), m);   /* NR TX - TN M */
              uint64_t X2 = mulm(TX[k], TX[k], m);
              uint64_t lhs = mulm(TN[k], L, m);
              uint64_t rhs = side == 0 ? mulm(M[k], subm(X2, M[k], m), m) : mulm(subm(M[k], X2, m), X2, m);
              if (lhs != rhs) ok = 0;
            }
            uint64_t mask = (uint64_t)G1[A[x].i].m | (uint64_t)G2[A[x].j].m << o2 | (uint64_t)G3[B[y].i].m << o3 | (uint64_t)G4[B[y].j].m << o4;
            if (ok && mask != 0 && mask != ((1ULL << np) - 1)) { hits++; printf("HIT %ld %d %lu\n", base, side, mask); fflush(stdout); }
          }
        }
      }
    }
    printf("BASE %ld candidates %ld hits %ld maxchunkA %ld maxchunkB %ld\n", base, cand, hits, maxA, maxB);
    fflush(stdout);
    free(G1); free(G2); free(G3); free(G4); free(jp); free(lp); base++;
    free(G1); free(G2); free(G3); free(G4); free(jp); base++;
  }
  return 0;
}
