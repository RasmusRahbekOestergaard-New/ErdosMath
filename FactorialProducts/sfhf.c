// Least prime p with n+1 equal values among f(1),...,f(p-1) mod p, where
//   mode 1: f(m) = superfactorial S(m) = 1!·2!·…·m!
//   mode 2: f(m) = hyperfactorial H(m) = 1^1·2^2·…·m^m
// Usage: sfhf mode lo hi report   -> prints every prime p in [lo,hi) whose largest multiplicity is >= report
// One prime per thread, Barrett reduction (p < 2^31), direct count array.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>
typedef unsigned __int128 u128;
typedef struct { uint64_t p, inv; } Mod;            // inv = floor(2^64 / p)
static inline uint64_t mul(const Mod *M, uint64_t a, uint64_t b) {
  uint64_t x = a * b;                                 // < p^2 < 2^62
  uint64_t q = (uint64_t)(((u128)x * M->inv) >> 64);
  uint64_t r = x - q * M->p;
  while (r >= M->p) r -= M->p;
  return r;
}
static inline uint64_t pw(const Mod *M, uint64_t a, uint64_t e) {
  uint64_t r = 1;
  while (e) { if (e & 1) r = mul(M, r, a); a = mul(M, a, a); e >>= 1; }
  return r;
}
int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage: %s mode lo hi report\n", argv[0]); return 1; }
  int mode = atoi(argv[1]); uint64_t lo = strtoull(argv[2], 0, 10), hi = strtoull(argv[3], 0, 10);
  int report = atoi(argv[4]);
  if (hi >= (1ULL << 31) || lo < 3) { fprintf(stderr, "need 3 <= lo, hi < 2^31\n"); return 1; }
  uint8_t *c = calloc(hi + 1, 1);
  for (uint64_t i = 2; i * i <= hi; i++) if (!c[i]) for (uint64_t j = i * i; j <= hi; j += i) c[j] = 1;
  uint64_t np = 0; for (uint64_t p = lo; p < hi; p++) np += !c[p];
  uint64_t *pr = malloc((np + 1) * 8); np = 0;
  for (uint64_t p = lo; p < hi; p++) if (!c[p]) pr[np++] = p;
  free(c);
  double t0 = omp_get_wtime();
  #pragma omp parallel
  {
    uint8_t *cnt = malloc(hi);
    #pragma omp for schedule(dynamic, 1)
    for (uint64_t i = 0; i < np; i++) {
      uint64_t p = pr[i]; Mod M = { p, UINT64_MAX / p };
      memset(cnt, 0, p);
      uint64_t f = 1, s = 1; int best = 0; uint64_t val = 0, ovf = 0;
      for (uint64_t m = 1; m < p; m++) {
        if (mode == 1) { f = mul(&M, f, m); s = mul(&M, s, f); }
        else s = mul(&M, s, pw(&M, m, m));
        uint8_t k = ++cnt[s];
        if (k == 255) ovf = 1;
        if (k > best || (k == best && s < val)) { best = k; val = s; }
      }
      if (ovf) best = 255;
      if (best >= report) {
        #pragma omp critical
        { printf("p=%llu count=%d value=%llu\n", (unsigned long long)p, best, (unsigned long long)val); fflush(stdout); }
      }
    }
    free(cnt);
  }
  fprintf(stderr, "primes=%llu time=%.1fs\n", (unsigned long long)np, omp_get_wtime() - t0);
}
