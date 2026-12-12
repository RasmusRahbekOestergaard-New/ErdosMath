// Erdős #1056 / OEIS A060427, fast version.
// For each prime p in [lo, hi): c(p) = max over residues r of #{1 <= m <= p-1 : m! = r mod p}.
// Prints primes with c(p) >= report. Works for p < 2^26.
// Speed-ups: 8 primes advance in lockstep per thread (independent multiply chains), and values
// are bucketed by their high 16 bits so counting uses a cache-resident 64 KiB table.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <omp.h>
typedef unsigned __int128 u128;
#ifndef LANES
#define LANES 4
#endif
#ifndef SHIFT
#define SHIFT 16
#endif
#if SHIFT > 16
typedef uint32_t low_t;
#else
typedef uint16_t low_t;
#endif
#ifdef __linux__
#include <sys/mman.h>
#endif
#define CHUNK 10000ULL

static uint8_t *sieve_upto(uint64_t n) {          // composite[i] = 1 for composite i
  uint8_t *c = calloc(n + 1, 1); c[0] = c[1] = 1;
  for (uint64_t i = 2; i * i <= n; i++) if (!c[i]) for (uint64_t j = i * i; j <= n; j += i) c[j] = 1;
  return c;
}

typedef struct { low_t *buf; uint32_t *pos; uint32_t cap; uint32_t nparts; } Bucket;

// count pass for one prime: returns max multiplicity, value in *val; -1 on bucket overflow
static int count_bucket(Bucket *b, uint8_t *cnt, uint64_t *val) {
  int best = 0;
  for (uint32_t part = 0; part < b->nparts; part++) {
    if (b->pos[part] > b->cap) return -1;
    memset(cnt, 0, 1 << SHIFT);
    low_t *q = b->buf + (uint64_t)part * b->cap;
    for (uint32_t i = 0; i < b->pos[part]; i++) {
      uint8_t c = ++cnt[q[i]];
      if (c > best) { best = c; *val = ((uint64_t)part << SHIFT) | q[i]; }
    }
  }
  return best;
}

static int slow_count(uint64_t p, uint64_t *val) {   // fallback, exact
  uint8_t *cnt = calloc(p, 1); uint64_t v = 1; int best = 0;
  for (uint64_t m = 1; m < p; m++) { v = (uint64_t)((u128)v * m % p); if (++cnt[v] > best) { best = cnt[v]; *val = v; } }
  free(cnt); return best;
}

int main(int argc, char **argv) {
  uint64_t lo = strtoull(argv[1], 0, 10), hi = strtoull(argv[2], 0, 10);
  int report = atoi(argv[3]);
  uint8_t *comp = sieve_upto(hi);
  uint64_t nchunks = (hi - lo + CHUNK - 1) / CHUNK;
  double t0 = omp_get_wtime();
  uint64_t total_steps = 0;
  #pragma omp parallel reduction(+:total_steps)
  {
    uint32_t maxparts = (uint32_t)(hi >> SHIFT) + 2;
    uint32_t cap = (1u << SHIFT) + 16 * (1u << (SHIFT / 2)) + 256;   // mean 2^SHIFT, sd 2^(SHIFT/2)
    Bucket B[LANES];
    for (int l = 0; l < LANES; l++) {
      size_t sz = (uint64_t)maxparts * cap * sizeof(low_t);
      B[l].buf = aligned_alloc(1 << 21, (sz + (1 << 21) - 1) & ~(size_t)((1 << 21) - 1));
#if defined(MADV_HUGEPAGE) && !defined(NOBUCKET)
      madvise(B[l].buf, sz, MADV_HUGEPAGE);
#endif
      B[l].pos = malloc(maxparts * sizeof(uint32_t)); B[l].cap = cap;
    }
    uint8_t *cnt = malloc(1 << SHIFT);
    #pragma omp for schedule(dynamic, 1)
    for (uint64_t ch = 0; ch < nchunks; ch++) {
      uint64_t a = lo + ch * CHUNK, z = a + CHUNK < hi ? a + CHUNK : hi;
      uint64_t ps[LANES]; int np = 0;
      uint64_t p = a;
      for (;;) {
        np = 0;
        while (np < LANES && p < z) { if (!comp[p]) ps[np++] = p; p++; }
        if (np == 0) break;
        uint64_t v[LANES], minv[LANES], pp[LANES], mmax = 0, mmin = UINT64_MAX;
        for (int l = 0; l < LANES; l++) {
          pp[l] = l < np ? ps[l] : ps[0];
          minv[l] = (uint64_t)(((u128)1 << 64) / pp[l]); v[l] = 1;
          B[l].nparts = (uint32_t)(pp[l] >> SHIFT) + 1;
          memset(B[l].pos, 0, B[l].nparts * sizeof(uint32_t));
          if (pp[l] - 1 > mmax) mmax = pp[l] - 1;
          if (pp[l] - 1 < mmin) mmin = pp[l] - 1;
        }
        // lockstep over m = 1..mmin, then finish each lane's tail
        for (uint64_t m = 1; m <= mmax; m++) {
          for (int l = 0; l < LANES; l++) {
            if (m > pp[l] - 1) continue;
            uint64_t x = v[l] * m;
            uint64_t q = (uint64_t)(((u128)x * minv[l]) >> 64);
            uint64_t r = x - q * pp[l];
            if (r >= pp[l]) r -= pp[l];
            v[l] = r;
            uint32_t part = (uint32_t)(r >> SHIFT);
            uint32_t k = B[l].pos[part]++;
            #ifndef NOBUCKET
            if (k < cap) B[l].buf[(uint64_t)part * cap + k] = (low_t)(r & ((1u << SHIFT) - 1));
#else
            (void)k;
#endif
          }
        }
        for (int l = 0; l < np; l++) {
          uint64_t val = 0;
          int c = count_bucket(&B[l], cnt, &val);
          if (c < 0) c = slow_count(pp[l], &val);
          total_steps += pp[l];
          if (c >= report) {
            #pragma omp critical
            { printf("p=%llu count=%d value=%llu\n", (unsigned long long)pp[l], c, (unsigned long long)val); fflush(stdout); }
          }
        }
      }
      if (getenv("VERBOSE"))
      #pragma omp critical
      { fprintf(stderr, "done chunk [%llu,%llu) t=%.0fs\n", (unsigned long long)a, (unsigned long long)z, omp_get_wtime() - t0); }
    }
  }
  double s = omp_get_wtime() - t0;
  fprintf(stderr, "steps=%.3g time=%.1fs ns/step(total, all threads)=%.3f\n", (double)total_steps, s, 1e9 * s / total_steps);
}
