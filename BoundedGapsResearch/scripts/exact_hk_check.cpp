// Independent cross-check of exact_hk.cpp by a different algorithm: element-by-element
// backtracking.  No parity reduction, no residue-class enumeration.
// Decides whether an admissible k-tuple 0 = h_1 < ... < h_k <= d exists (WLOG h_1 = 0 by translation).
// State: for each prime p <= k the set of residues occupied so far.  A new element h is allowed
// only if it does not complete a full residue system for any p.  Pruning (sound): the number of
// still-allowed positions > current one must be >= number of elements still needed; "allowed" is
// monotone decreasing along a branch, so this never discards a solution.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cstdint>
static int K, D; static std::vector<int> P; static unsigned long long nodes=0;
static std::vector<uint64_t> occ; static std::vector<int> cnt; static int sol[128];
static bool ok(int h){ for(size_t i=0;i<P.size();i++){ int p=P[i]; if(cnt[i]==p-1 && !((occ[i]>>(h%p))&1)) return false;} return true; }
static bool dfs(int have, int last){
    nodes++;
    if(have==K) return true;
    // allowed candidates after 'last'
    int cand[256], nc=0;
    for(int h=last+1;h<=D;h++) if(ok(h)) cand[nc++]=h;
    for(int j=0;j<nc;j++){
        if(have + (nc-j) < K) return false;
        int h=cand[j]; if(!ok(h)) continue;
        std::vector<int> ch;
        for(size_t i=0;i<P.size();i++){ int r=h%P[i]; if(!((occ[i]>>r)&1)){ occ[i]|=1ULL<<r; cnt[i]++; ch.push_back(i);} }
        sol[have]=h;
        bool r=dfs(have+1,h);
        if(r) return true;
        for(int i:ch){ occ[i]&=~(1ULL<<(h%P[i])); cnt[i]--; }
    }
    return false;
}
int main(int argc,char**argv){ K=atoi(argv[1]); D=atoi(argv[2]);
    for(int p=2;p<=K;p++){bool pr=true;for(int q=2;q*q<=p;q++)if(p%q==0)pr=false;if(pr)P.push_back(p);}    
    occ.assign(P.size(),0); cnt.assign(P.size(),0);
    for(size_t i=0;i<P.size();i++){occ[i]=1;cnt[i]=1;} sol[0]=0;
    bool r=dfs(1,0);
    printf("check k=%d d=%d exists=%s nodes=%llu",K,D,r?"YES":"NO",nodes);
    if(r){printf(" witness=[");for(int i=0;i<K;i++)printf("%s%d",i?",":"",sol[i]);printf("]");}
    printf("\n"); return 0; }
