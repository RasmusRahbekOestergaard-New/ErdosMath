/* Erdos 307, level 60, Case 2, small-r regime: Legendre-wheel sieve of the largest prime r.
 *
 * Input lines: p1 ... p59 (a base R; r > max R must be prime).  For prime r and odd p in R:
 *    r*alpha + M' == r*N' (mod p),  r*N' != 0 (mod p),
 * so both squares force (r | p) = (N' | p).  Mod 2^6 we require r*alpha + M' and r*beta + M' to be
 * squares mod 64.  Every r in (max R, B] passing all of these (for every odd p in R) is printed;
 * it must then pass the exact test (check_qsieve.py).  A wheel W = 64*3*5*...*23 enumerates
 * the residues allowed by the first primes; the remaining odd p in R are tested incrementally.
 * Usage: qsieve B < bases
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int legendre(long a, long p) {                 /* a mod p, p odd prime: 1, -1, 0 */
  a %= p; if (a < 0) a += p; if (a == 0) return 0;
  long r = 1, b = a, e = (p - 1) / 2;
  while (e) { if (e & 1) r = r * b % p; b = b * b % p; e >>= 1; }
  return r == 1 ? 1 : -1;
}
static long resmod(const int *R, int n, long m, long *Mm) {   /* N' mod m, M' mod m */
  long M = 1 % m, N = 0;
  for (int i = 0; i < n; i++) { N = (N * R[i] + M) % m; M = M * R[i] % m; }
  *Mm = M; return N;
}

int main(int argc, char **argv) {
  long B = atol(argv[1]);
  const int WP[8] = {3, 5, 7, 11, 13, 17, 19, 23};
  int R[64]; long base = 0, total_cand = 0, total_out = 0;
  uint8_t sq64[64] = {0}; for (int x = 0; x < 64; x++) sq64[x * x % 64] = 1;
  while (1) {
    int n = 0; for (; n < 59; n++) if (scanf("%d", &R[n]) != 1) break;
    if (n < 59) break;
    int inR[2000] = {0}; for (int i = 0; i < n; i++) inR[R[i]] = 1;
    for (int t = 0; t < 8; t++) if (!inR[WP[t]]) { fprintf(stderr, "base %ld lacks %d\n", base, WP[t]); return 1; }
    /* mod 64 allowed residues */
    long M64, N64 = resmod(R, n, 64, &M64);
    long a64 = (N64 + 2 * M64) % 64, b64 = ((N64 - 2 * M64) % 64 + 64) % 64;
    /* allowed residue sets for wheel primes and the other odd primes in R */
    int op[64], nop = 0;                    /* odd primes of R not in the wheel */
    for (int i = 0; i < n; i++) if (R[i] > 23) op[nop++] = R[i];
    if (getenv("QS_NOP")) nop = atoi(getenv("QS_NOP"));   /* testing only: use fewer primes */
    static uint8_t ok[64][2000];
    for (int i = 0; i < nop; i++) {
      long p = op[i], Mm, Np = resmod(R, n, p, &Mm); int want = legendre(Np, p);
      for (long x = 0; x < p; x++) ok[i][x] = (legendre(x, p) == want);
    }
    /* build wheel residues by CRT: start with mod 64 */
    long W = 64; long *res = malloc(sizeof(long) * 64); long nr = 0;
    for (long x = 1; x < 64; x += 2) if (sq64[(x * a64 + M64) % 64] && sq64[(x * b64 + M64) % 64]) res[nr++] = x;
    for (int t = 0; t < 8; t++) {
      long p = WP[t], Mm, Np = resmod(R, n, p, &Mm); int want = legendre(Np, p);
      long *nres = malloc(sizeof(long) * nr * p); long nn = 0;
      for (long i = 0; i < nr; i++) for (long k = 0; k < p; k++) {
        long x = res[i] + k * W; if (legendre(x, p) == want) nres[nn++] = x;
      }
      free(res); res = nres; nr = nn; W *= p;
    }
    /* incremental residues of each candidate modulo the other primes */
    long lo = R[n - 1] + 1, cand = 0, out = 0;
    long *wmod = malloc(sizeof(long) * nop); for (int i = 0; i < nop; i++) wmod[i] = W % op[i];
    for (long i = 0; i < nr; i++) {
      long r0 = res[i];
      long rm[64]; for (int t = 0; t < nop; t++) rm[t] = r0 % op[t];
      for (long r = r0; r <= B; r += W) {
        if (r >= lo) {
          cand++;
          int t = 0; while (t < nop && ok[t][rm[t]]) t++;
          if (t == nop) { out++; if (!getenv("QS_QUIET")) printf("CAND %ld %ld\n", base, r); }
        }
        for (int t = 0; t < nop; t++) { rm[t] += wmod[t]; if (rm[t] >= op[t]) rm[t] -= op[t]; }
      }
    }
    printf("BASE %ld wheel-residues %ld candidates %ld survivors %ld\n", base, nr, cand, out);
    fflush(stdout);
    total_cand += cand; total_out += out;
    free(res); free(wmod); base++;
  }
  printf("TOTAL bases %ld B %ld candidates %ld survivors %ld\n", base, B, total_cand, total_out);
  return 0;
}
