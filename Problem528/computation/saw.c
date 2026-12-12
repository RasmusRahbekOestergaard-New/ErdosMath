/* Exact counts of self-avoiding walks c_n and bridges b_n on the square lattice Z^2.
   A bridge (in the x-direction) is a SAW with x_0 < x_j <= x_n for 1 <= j <= n.
   Usage: ./saw N    (prints n, c_n, b_n for 1 <= n <= N)
   Brute-force depth-first search; the first step is fixed to +x for c_n (factor 4),
   and bridges must start with +x. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define L 64
#define OFF 32
static unsigned char vis[L][L];
static unsigned long long c[64], b[64];
static int N;
static const int dx[4] = {1, -1, 0, 0}, dy[4] = {0, 0, 1, -1};
/* maxx = max x over j >= 1 visited so far; bridge = still possible (all x_j > 0 for j >= 1) */
static void dfs(int x, int y, int n, int maxx, int bridge) {
  c[n]++;
  if (bridge && x == maxx) b[n]++;
  if (n == N) return;
  for (int d = 0; d < 4; d++) {
    int nx = x + dx[d], ny = y + dy[d];
    if (vis[nx][ny]) continue;
    vis[nx][ny] = 1;
    dfs(nx, ny, n + 1, nx > maxx ? nx : maxx, bridge && nx > OFF);
    vis[nx][ny] = 0;
  }
}
int main(int argc, char **argv) {
  N = argc > 1 ? atoi(argv[1]) : 16;
  if (N >= OFF - 1) return 1;
  vis[OFF][OFF] = 1; vis[OFF + 1][OFF] = 1;
  dfs(OFF + 1, OFF, 1, OFF + 1, 1);
  /* c_n: by symmetry, 4 times the walks starting with +x. b_n: bridges start with +x. */
  for (int n = 1; n <= N; n++) printf("%d %llu %llu\n", n, 4 * c[n], b[n]);
  return 0;
}
