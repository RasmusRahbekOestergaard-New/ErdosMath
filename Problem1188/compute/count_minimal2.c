/* Count minimal distinct covering systems with all moduli in [2, x]  (Erdős Problem 1188),
 * second, faster algorithm, used to cross-check count_minimal.c and to go further.
 *
 * Same reduction as count_minimal.c: only "eligible" moduli can occur (every p^e || n
 * divides another eligible modulus), and L = lcm of the eligible moduli is a common period.
 *
 * Search: let r be the least residue mod L not yet covered.  Some class of the system
 * contains r; branch on the eligible modulus n of the least-index such class, give it the
 * residue r mod n, and forbid the residue r mod m for every undecided modulus m of smaller
 * index (they cannot contain r, by the choice of n).  Each system is produced exactly once.
 * When everything is covered the undecided moduli must stay unused (a further class would
 * have no private residue).  A chosen class that loses all private residues is pruned.
 * Usage: ./count_minimal2 x
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static int E[64], nE, L;
static uint8_t *cnt;
static int32_t *owner;
static int priv[64];
static int used[64];
static uint64_t forb[64];     /* forbidden residues for undecided modulus i (n <= 64) */
static long long uncovered;
static unsigned long long total, bySize[65];
static int chosen;
static long long capRest;     /* sum of L/n over undecided moduli */

static long long gcdll(long long a, long long b) { while (b) { long long t = a % b; a = b; b = t; } return a; }

static int add_class(int d, int n, int a) {
  int ok = 1, id = d + 1, p = 0;
  for (int r = a; r < L; r += n) {
    if (cnt[r] == 0) { uncovered--; p++; }
    else if (cnt[r] == 1) { int o = owner[r] - 1; if (--priv[o] == 0) ok = 0; }
    cnt[r]++; owner[r] += id;
  }
  priv[d] = p;
  return ok && p > 0;
}
static void remove_class(int d, int n, int a) {
  int id = d + 1;
  for (int r = a; r < L; r += n) {
    cnt[r]--; owner[r] -= id;
    if (cnt[r] == 0) uncovered++;
    else if (cnt[r] == 1) { int o = owner[r] - 1; priv[o]++; }
  }
}

static void dfs(int start) {
  if (uncovered == 0) { total++; bySize[chosen]++; return; }
  if (uncovered > capRest) return;
  int r = start;
  while (cnt[r]) r++;
  uint64_t saved[64];
  for (int i = 0; i < nE; i++) saved[i] = forb[i];
  for (int i = 0; i < nE; i++) {
    if (used[i]) continue;
    int n = E[i], a = r % n;
    if (forb[i] >> a & 1) continue;
    used[i] = 1; capRest -= L / n; chosen++;
    if (add_class(i, n, a)) dfs(r + 1);
    remove_class(i, n, a);
    used[i] = 0; capRest += L / n; chosen--;
    forb[i] |= 1ULL << a;   /* later branches: modulus i does not contain r */
  }
  for (int i = 0; i < nE; i++) forb[i] = saved[i];
}

int main(int argc, char **argv) {
  int x = argc > 1 ? atoi(argv[1]) : 12;
  if (x > 64) { fprintf(stderr, "x <= 64 only\n"); return 1; }
  int in[65] = {0};
  for (int n = 2; n <= x; n++) in[n] = 1;
  for (int changed = 1; changed;) {
    changed = 0;
    for (int n = 2; n <= x; n++) if (in[n]) {
      int m = n;
      for (int p = 2; p <= m; p++) if (m % p == 0) {
        int pe = 1; while (m % p == 0) { m /= p; pe *= p; }
        int found = 0;
        for (int k = pe; k <= x; k += pe) if (k != n && in[k]) { found = 1; break; }
        if (!found) { in[n] = 0; changed = 1; break; }
      }
    }
  }
  long long l = 1; nE = 0;
  for (int n = 2; n <= x; n++) if (in[n]) { E[nE++] = n; l = l / gcdll(l, n) * n; }
  if (nE == 0) { printf("%d 0\n", x); return 0; }
  if (l > 400000000LL) { fprintf(stderr, "L too large\n"); return 1; }
  L = (int)l;
  fprintf(stderr, "x=%d eligible:", x);
  for (int i = 0; i < nE; i++) fprintf(stderr, " %d", E[i]);
  fprintf(stderr, "  L=%d\n", L);
  cnt = calloc(L, 1); owner = calloc(L, sizeof(int32_t));
  for (int i = 0; i < nE; i++) capRest += L / E[i];
  uncovered = L;
  dfs(0);
  printf("%d %llu\n", x, total);
  fprintf(stderr, "by number of classes:");
  for (int k = 0; k <= nE; k++) if (bySize[k]) fprintf(stderr, " %d:%llu", k, bySize[k]);
  fprintf(stderr, "\n");
  return 0;
}
