/* Count minimal distinct covering systems with all moduli in [2, x]  (Erdős Problem 1188).
 *
 * F(x) = number of finite sets {a_i mod n_i} with distinct n_i in [2, x] that cover Z and
 * such that no proper subset covers Z.  A finite system covers Z iff it covers Z/L for any
 * common multiple L of its moduli, and it is minimal iff every class has a "private"
 * residue mod L covered by no other class.
 *
 * Pruning used (all exact, none heuristic):
 *  1. Eligible moduli.  In a minimal covering system, if p^e || n_i then p^e divides some
 *     other modulus n_j (otherwise the set left uncovered by the other classes is invariant
 *     under a shift that moves it out of the class a_i mod n_i, so it is empty, and the
 *     class a_i mod n_i is redundant).  So only moduli in the largest subset E of [2,x]
 *     with this property can occur, and L = lcm(E) is a common period.
 *  2. Capacity: the residues still uncovered must be coverable by the moduli not yet
 *     decided, so  #uncovered <= sum over undecided n of L/n.
 *  3. Privacy: residues are only ever added, so a class that has lost all private residues
 *     never regains one.
 * Usage: ./count_minimal x
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int E[64], nE, L;
static uint8_t *cnt;          /* how many chosen classes contain residue r */
static int32_t *owner;        /* sum of (depth+1) of classes containing r: the owner when cnt==1 */
static int priv[64];          /* private residues of the class chosen at depth d (or -1 if skipped) */
static long long capRest[65]; /* sum_{d' >= d} L / E[d'] */
static long long uncovered;
static unsigned long long total;
static unsigned long long bySize[64];
static int chosen;

static long long gcdll(long long a, long long b) { while (b) { long long t = a % b; a = b; b = t; } return a; }

static int add_class(int d, int n, int a) {
  /* returns 1 if every earlier class keeps a private residue */
  int ok = 1, id = d + 1, p = 0;
  for (int r = a; r < L; r += n) {
    if (cnt[r] == 0) { uncovered--; p++; }
    else if (cnt[r] == 1) { int o = owner[r] - 1; if (--priv[o] == 0) ok = 0; }
    cnt[r]++; owner[r] += id;
  }
  priv[d] = p;
  if (p == 0) ok = 0;
  return ok;
}
static void remove_class(int d, int n, int a) {
  int id = d + 1;
  for (int r = a; r < L; r += n) {
    cnt[r]--; owner[r] -= id;
    if (cnt[r] == 0) uncovered++;
    else if (cnt[r] == 1) { int o = owner[r] - 1; priv[o]++; }
  }
  priv[d] = -1;
}

static void dfs(int d) {
  if (uncovered == 0) {
    /* covered; every chosen class has priv > 0 by pruning. Remaining moduli must be skipped:
       adding any further class would leave it without a private residue. */
    total++; bySize[chosen]++;
    return;
  }
  if (d == nE) return;
  if (uncovered > capRest[d]) return;
  int n = E[d];
  /* option: skip */
  priv[d] = -1;
  dfs(d + 1);
  for (int a = 0; a < n; a++) {
    if (add_class(d, n, a)) { chosen++; dfs(d + 1); chosen--; }
    remove_class(d, n, a);
  }
}

int main(int argc, char **argv) {
  int x = argc > 1 ? atoi(argv[1]) : 12;
  int in[256] = {0};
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
  L = (int)l;
  fprintf(stderr, "x=%d eligible:", x);
  for (int i = 0; i < nE; i++) fprintf(stderr, " %d", E[i]);
  fprintf(stderr, "  L=%d\n", L);
  if (nE == 0) { printf("%d 0\n", x); return 0; }
  cnt = calloc(L, 1); owner = calloc(L, sizeof(int32_t));
  capRest[nE] = 0;
  for (int d = nE - 1; d >= 0; d--) capRest[d] = capRest[d + 1] + L / E[d];
  uncovered = L;
  dfs(0);
  printf("%d %llu\n", x, total);
  fprintf(stderr, "by number of classes:");
  for (int k = 0; k <= nE; k++) if (bySize[k]) fprintf(stderr, " %d:%llu", k, bySize[k]);
  fprintf(stderr, "\n");
  return 0;
}
