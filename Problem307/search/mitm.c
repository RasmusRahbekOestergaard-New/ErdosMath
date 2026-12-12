/* Erdos 307, level 60, Case 2, large-r regime ("Stage A"): window search.
 *
 * Input lines: n lo hi p1 ... pn   (base R of n <= 60 elements, window (lo, hi) from window_prep.py).
 * Lists every subset T of R with lo < sum_T 1/p < hi by a Schroeppel-Shamir meet-in-the-middle
 * (four quarters; stream G1+G2 ascending, stream G3+G4 descending, two pointers), and tests the
 * exact identity, for P = T and for P = R - T (Q' = R - P):
 *        num P * num Q' == Y' * (X - Y')        X = prod P, Y' = prod Q'
 * modulo two primes near 2^61.  (This is A*B' + Y'/X = 1, notes.md section 4.)  Pairs passing both
 * are printed as HIT lines with the bitmask of T for an exact check.  Doubles carry the sums; the
 * window is widened by the caller (margin 1e-13 >> rounding error ~1.3e-14).
 * mode "plant": also accepts a target mask and reports whether it was enumerated (self-test).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef unsigned __int128 u128;
static const uint64_t MOD[2] = {2305843009213693951ULL /* 2^61-1 */, 2305843009213693921ULL};
static inline uint64_t mulm(uint64_t a, uint64_t b, uint64_t m) { return (u128)a * b % m; }
static uint64_t powm(uint64_t a, uint64_t e, uint64_t m) { uint64_t r = 1; while (e) { if (e & 1) r = mulm(r, a, m); a = mulm(a, a, m); e >>= 1; } return r; }

typedef struct { double s; uint64_t mask; uint64_t X[2], N[2]; } Ent;   /* subset of a quarter */
static int cmp_ent(const void *a, const void *b) { double x = ((Ent*)a)->s, y = ((Ent*)b)->s; return (x > y) - (x < y); }

static Ent *build(const int *pr, int off, int n, long *cnt) {
  long sz = 1L << n; Ent *e = malloc(sz * sizeof(Ent));
  for (long m = 0; m < sz; m++) {
    double s = 0; uint64_t X[2] = {1, 1}, N[2] = {0, 0};
    for (int i = 0; i < n; i++) if (m >> i & 1) {
      s += 1.0 / pr[off + i];
      for (int k = 0; k < 2; k++) { N[k] = (mulm(N[k], pr[off + i], MOD[k]) + X[k]) % MOD[k]; X[k] = mulm(X[k], pr[off + i], MOD[k]); }
    }
    e[m].s = s; e[m].mask = (uint64_t)m << off;
    memcpy(e[m].X, X, sizeof X); memcpy(e[m].N, N, sizeof N);
  }
  qsort(e, sz, sizeof(Ent), cmp_ent); *cnt = sz; return e;
}
/* union of disjoint subsets: X = Xa Xb, N = Na Xb + Xa Nb */
static inline void join(const Ent *a, const Ent *b, Ent *o) {
  o->s = a->s + b->s; o->mask = a->mask | b->mask;
  for (int k = 0; k < 2; k++) { o->X[k] = mulm(a->X[k], b->X[k], MOD[k]); o->N[k] = (mulm(a->N[k], b->X[k], MOD[k]) + mulm(a->X[k], b->N[k], MOD[k])) % MOD[k]; }
}

/* heap stream over A (+) B, ascending if dir = +1 (B scanned forward), descending if dir = -1 */
typedef struct { double s; int i, j; } HN;
typedef struct { Ent *A, *B; long na, nb; int dir; HN *h; long hn; } Stream;
static void hdown(HN *h, long n, long i, int dir) {
  for (;;) { long l = 2 * i + 1, r = l + 1, b = i;
    if (l < n && dir * (h[l].s - h[b].s) < 0) b = l;
    if (r < n && dir * (h[r].s - h[b].s) < 0) b = r;
    if (b == i) return;
    HN t = h[i]; h[i] = h[b]; h[b] = t; i = b; }
}
static void sinit(Stream *st, Ent *A, long na, Ent *B, long nb, int dir) {
  st->A = A; st->B = B; st->na = na; st->nb = nb; st->dir = dir; st->h = malloc(na * sizeof(HN)); st->hn = na;
  for (long i = 0; i < na; i++) { int j = dir > 0 ? 0 : nb - 1; st->h[i].s = A[i].s + B[j].s; st->h[i].i = i; st->h[i].j = j; }
  for (long i = na / 2; i >= 0; i--) hdown(st->h, na, i, dir);
}
static int snext(Stream *st, HN *out) {
  if (st->hn == 0) return 0;
  HN t = st->h[0]; *out = t;
  int nj = t.j + st->dir;
  if (nj >= 0 && nj < st->nb) { st->h[0].s = st->A[t.i].s + st->B[nj].s; st->h[0].j = nj; }
  else st->h[0] = st->h[--st->hn];
  hdown(st->h, st->hn, 0, st->dir);
  return 1;
}

int main(int argc, char **argv) {
  int plant = argc > 1 && !strcmp(argv[1], "plant");
  char line[8192]; long base = 0;
  while (fgets(line, sizeof line, stdin)) {
    double lo, hi; int pr[64], np; uint64_t target = 0; int off = 0, n;
    if (sscanf(line, "%d %lf %lf%n", &np, &lo, &hi, &n) != 3) continue;
    off = n;
    if (np < 4 || np > 60) return 1;
    for (int i = 0; i < np; i++) { if (sscanf(line + off, "%d%n", &pr[i], &n) != 1) return 1; off += n; }
    if (plant) sscanf(line + off, "%lu", &target);
    /* totals over R: M = prod, NR = num, both mod each prime */
    uint64_t M[2] = {1, 1}, NR[2] = {0, 0};
    for (int i = 0; i < np; i++) for (int k = 0; k < 2; k++) { NR[k] = (mulm(NR[k], pr[i], MOD[k]) + M[k]) % MOD[k]; M[k] = mulm(M[k], pr[i], MOD[k]); }
    long n1, n2, n3, n4;
    int q1 = (np + 3) / 4, q2 = (np + 2) / 4, q3 = (np + 1) / 4, q4 = np / 4;
    Ent *G1 = build(pr, 0, q1, &n1), *G2 = build(pr, q1, q2, &n2), *G3 = build(pr, q1 + q2, q3, &n3),
        *G4 = build(pr, q1 + q2 + q3, q4, &n4);
    Stream SA, SB; sinit(&SA, G1, n1, G2, n2, +1); sinit(&SB, G3, n3, G4, n4, -1);
    /* ring buffer of stream-B entries whose sums lie in [lo - a, hi - a) */
    long cap = 1 << 20, qh = 0, qt = 0; HN *q = malloc(cap * sizeof(HN));
    HN a, b; int haveb = snext(&SB, &b);
    long cand = 0, hits = 0, found_plant = 0;
    while (snext(&SA, &a)) {
      double up = hi - a.s, dn = lo - a.s;
      while (qh < qt && q[qh % cap].s >= up) qh++;            /* too large now, never again */
      while (haveb && b.s > dn) {                              /* pull everything above dn */
        if (b.s < up) { if (qt - qh == cap) { fprintf(stderr, "buffer overflow\n"); return 2; } q[qt++ % cap] = b; }
        haveb = snext(&SB, &b);
      }
      Ent Aa; int havea = 0;
      for (long t = qh; t < qt; t++) {
        const HN *e = &q[t % cap];
        if (e->s <= dn) continue;
        if (!havea) { join(&G1[a.i], &G2[a.j], &Aa); havea = 1; }
        Ent Bb, T; join(&G3[e->i], &G4[e->j], &Bb); join(&Aa, &Bb, &T); cand++;
        if (plant && T.mask == target) found_plant = 1;
        /* P = T and P = R - T */
        for (int side = 0; side < 2; side++) {
          int ok = 1;
          for (int k = 0; k < 2 && ok; k++) {
            uint64_t m = MOD[k], X, NP, Y, NQ;
            uint64_t TX = T.X[k], TN = T.N[k];
            uint64_t TXi = powm(TX, m - 2, m), CX = mulm(M[k], TXi, m);           /* prod of complement */
            uint64_t CN = mulm((NR[k] + m - mulm(TN, CX, m)) % m, TXi, m);       /* num of complement */
            if (side == 0) { X = TX; NP = TN; Y = CX; NQ = CN; } else { X = CX; NP = CN; Y = TX; NQ = TN; }
            if (mulm(NP, NQ, m) != mulm(Y, (X + m - Y) % m, m)) ok = 0;
          }
          if (ok && T.mask != 0 && T.mask != ((1ULL << np) - 1)) { hits++; printf("HIT %ld %d %lu\n", base, side, T.mask); fflush(stdout); }
        }
      }
    }
    printf("BASE %ld candidates %ld hits %ld%s\n", base, cand, hits, plant ? (found_plant ? " plant-found" : " PLANT-MISSED") : "");
    fflush(stdout);
    free(G1); free(G2); free(G3); free(G4); free(SA.h); free(SB.h); free(q); base++;
  }
  return 0;
}
