"""Numerical checks of the strengthened slab lemma (README section 7), Grotzsch graph.

    python3 strong_slab_test.py SEED check   adversarial search for f > bound (every face, every lean)
    python3 strong_slab_test.py SEED cover   largest f where the lemma does not give 1/50

The bound uses tau <= 1 for the partial class (as in the statement): for each face C and lean
sigma whose 10 halves are all feasible, f <= 1/50 - 3e/100 - e^2/50 + Bbar, e = x(singles) + 3x(free).
"""
import sys, itertools, numpy as np
sys.path.insert(0, '.')
from away_region import T, A, E, n, FACES
combos=[]  # (U, Pi_vec, F, Pp, BadFF, BadFP, BadPP, sidevec)
def adjpos(a,b): return (a-b)%5 in (1,4)
for C in FACES:
    pos={v:k for k,v in enumerate(C)}; typ={}
    for v in range(n):
        if v in pos: typ[v]=('c',pos[v]); continue
        S=[pos[u] for u in C if A[v,u]]
        if len(S)==2:
            j=next(k for k in range(5) if set(S)=={(k-1)%5,(k+1)%5}); typ[v]=('s',j)
        elif len(S)==1: typ[v]=('1',S[0])
        else: typ[v]=('0',None)
    singles=[v for v in range(n) if typ[v][0]=='1']
    Uvec=np.array([1.0 if typ[v][0]=='1' else (3.0 if typ[v][0]=='0' else 0) for v in range(n)])
    for sig in itertools.product((1,-1),repeat=len(singles)):
        sg=dict(zip(singles,sig))
        for i in range(5):
            pi={}
            for v in range(n):
                t,k=typ[v]
                if t in 'cs': pi[v]=k
                elif t=='0': pi[v]=i
                else:
                    q=k
                    if q==(i-1)%5: pi[v]=i
                    elif q==(i+3)%5: pi[v]=(i+2)%5
                    elif q==(i+1)%5: pi[v]=(q+sg[v])%5
                    else: pi[v]=(i+1)%5
            for p in ((i+3)%5,(i+4)%5):
                F=np.array([1.0 if pi[v] in (i,(i+2)%5) else 0 for v in range(n)])
                Pp=np.array([1.0 if pi[v]==p else 0 for v in range(n)])
                B=np.zeros((3,n,n))
                for a,b in E:
                    if adjpos(pi[a],pi[b]): continue
                    ka=2 if F[a] else (1 if Pp[a] else 0); kb=2 if F[b] else (1 if Pp[b] else 0)
                    if ka and kb:
                        idx={(2,2):0,(2,1):1,(1,2):1,(1,1):2}[(ka,kb)]; B[idx,a,b]=1
                combos.append((C,sg,i,p,Uvec,F,Pp,B))
K=len(combos); print(K,'combos',flush=True)
# group by (face, sigma): 10 combos each
groups={}
for k,cmb in enumerate(combos): groups.setdefault((tuple(cmb[0]),tuple(sorted(cmb[1].items()))),[]).append(k)
G=list(groups.values())
Uv=np.array([c[4] for c in combos]); Fv=np.array([c[5] for c in combos]); Pv=np.array([c[6] for c in combos]); Bm=np.array([c[7] for c in combos])
def strong(x, tau_one=True, all_groups=False):
    eps=Uv@x; Pi=Fv@x; mp=Pv@x
    t=0.5-Pi; feas=(t>=0)&(t<=mp+1e-15)
    tau=np.where(mp>0,np.clip(t/np.maximum(mp,1e-300),0,1),0)
    if tau_one: tau=np.ones_like(tau)
    q=np.einsum('kab,a,b->k',Bm[:,0],x,x)+tau*np.einsum('kab,a,b->k',Bm[:,1],x,x)+tau**2*np.einsum('kab,a,b->k',Bm[:,2],x,x)
    vals=[]
    for g in G:
        if not feas[g].all(): continue
        e=eps[g[0]]; vals.append(0.02-0.03*e-e*e/50+q[g].mean())
    return min(vals) if vals else np.inf
if __name__=='__main__':
    mode=sys.argv[2]; rng=np.random.default_rng(int(sys.argv[1])); best=-1
    if mode=='check':      # inequality f <= bound for every feasible (face, lean)
        obj=lambda x: T.f(x)[0]-strong(x)
        for trial in range(20):
            x=rng.dirichlet(np.ones(n)*rng.choice([0.3,1,3,10])); v=obj(x); s=0.05
            for it in range(1500):
                y=np.clip(x+rng.normal(0,s,n)*(rng.random(n)<0.4),0,None); y/=y.sum(); w=obj(y)
                if w>v: x,v=y,w
                if it%300==299: s*=0.6
            if v>best: best,bx=v,x
        print('max over x of f - min bound =',best,np.round(bx,3),flush=True)
    else:                  # coverage
        for trial in range(20):
            while True:
                x=rng.dirichlet(np.ones(n)*rng.choice([0.3,1,3]))
                if strong(x)>0.02: break
            v=T.f(x)[0]; s=0.05
            for it in range(1500):
                y=np.clip(x+rng.normal(0,s,n)*(rng.random(n)<0.4),0,None); y/=y.sum()
                if strong(y)<=0.02: continue
                w=T.f(y)[0]
                if w>v: x,v=y,w
                if it%300==299: s*=0.6
            if v>best: best,bx=v,x
        print('coverage: max 50f where the lemma does not give 1/50 ~',round(50*best,4),np.round(bx,3),flush=True)
