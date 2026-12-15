// Exhaustive (non-randomised) determination of H(k), the minimal diameter of an
// admissible k-tuple.
//
// Claim proved by a run "k d": whether there is an admissible k-tuple inside [0,d] (d even).
//
// Reduction.  A k-tuple is admissible iff for every prime p <= k it misses a residue
// class mod p (primes p > k cannot be covered by k elements).
//  * p = 2: all elements have the same parity; translating by 1 if needed, the tuple lies in
//    the even numbers of [0,d], i.e. it is {2m : m in S}, S subset of [0, d/2].
//  * odd p <= k: {2m} misses a class mod p iff S misses a class mod p.
// So an admissible k-tuple of diameter <= d exists iff there is a choice of one residue class
// r_p mod p for every odd prime p <= k such that [0,d/2] minus the union of those classes has
// >= k elements.  We enumerate ALL such choices by depth-first search over primes 3,5,7,...
// pruning a branch only when the survivor count is already < k (removing more classes can only
// lower it), so the search is exhaustive.  No symmetry reduction is used.
#include <cstdio>
#include <cstdlib>
#include <vector>
typedef unsigned __int128 u128;
static int K, N; // N = d/2+1 positions
static std::vector<int> P;
static std::vector<std::vector<u128>> cls; // cls[i][r] = mask of m == r mod P[i]
static unsigned long long nodes = 0, leaves = 0;
static u128 found = 0; static bool have = false; static int bestcnt = 0;
static inline int pc(u128 x){return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64));}
static void dfs(size_t i, u128 S){
    nodes++;
    if (i == P.size()){ int c = pc(S); if (c < K) return; leaves++; if(c>bestcnt){bestcnt=c;} if(!have){have=true;found=S;} return; }
    for (int r = 0; r < P[i]; r++){
        u128 T = S & ~cls[i][r];
        if (pc(T) >= K) dfs(i+1, T);
    }
}
int main(int argc, char** argv){
    K = atoi(argv[1]); int d = atoi(argv[2]);
    if (d % 2 || d/2+1 > 128) { fprintf(stderr,"bad d\n"); return 2; }
    N = d/2 + 1;
    for (int p = 3; p <= K; p += 2){ bool pr = true; for(int q=3;q*q<=p;q+=2) if(p%q==0) pr=false; if(pr) P.push_back(p);}    
    for (int p : P){ std::vector<u128> v(p,0); for(int m=0;m<N;m++) v[m%p] |= ((u128)1)<<m; cls.push_back(v);}    
    u128 full = (N==128)? ~(u128)0 : ((((u128)1)<<N)-1);
    dfs(0, full);
    printf("k=%d d=%d exists=%s nodes=%llu complete_assignments=%llu", K, d, have?"YES":"NO", nodes, leaves);
    if (have){ printf(" max_survivors=%d witness=[", bestcnt); int c=0; bool first=true; int base=-1;
        for(int m=0;m<N && c<K;m++) if((found>>m)&1){ if(base<0) base=m; printf("%s%d", first?"":",", 2*(m-base)); first=false; c++; } printf("]"); }
    printf("\n");
    return 0;
}
