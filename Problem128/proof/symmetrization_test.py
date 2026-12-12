import sys, numpy as np
sys.path.insert(0,'../search')
from template_opt import Template
G=[(i,(i+1)%5) for i in range(5)]+[(5+i,(i-1)%5) for i in range(5)]+[(5+i,(i+1)%5) for i in range(5)]+[(5+i,10) for i in range(5)]
T=Template(11,G)
def f(x): return T.f(x)[0]
# D5 action: rotation i->i+1, reflection i->-i on both u and w indices
def perms():
    P=[]
    for r in range(5):
        for s in (1,-1):
            p=[(s*i+r)%5 for i in range(5)]
            P.append(p+[5+j for j in p]+[10])
    return P
P=perms()
for p in P:  # check automorphisms
    assert {frozenset((p[u],p[v])) for u,v in G}=={frozenset(e) for e in G}
def sym(x): return np.mean([x[np.argsort(p)] for p in P],0)
rng=np.random.default_rng(0)
worst=-1
for k in range(20000):
    x=rng.dirichlet(np.ones(11)*rng.choice([0.3,1,3]))
    d=f(x)-f(sym(x))
    if d>worst: worst=d; wx=x
print('random: max f(x)-f(xbar) =',worst*50,'(units of 1/50)')
# hill-climb the difference
def climb(x,steps=4000,s=0.03):
    v=f(x)-f(sym(x))
    for i in range(steps):
        y=np.clip(x+rng.normal(0,s,11)*(rng.random(11)<0.4),0,None); y/=y.sum()
        w=f(y)-f(sym(y))
        if w>v: x,v=y,w
        if i%800==799: s*=0.6
    return x,v
best=max((climb(wx if t==0 else rng.dirichlet(np.ones(11))) for t in range(15)),key=lambda r:r[1])
x,v=best
print('adversarial: max f(x)-f(xbar) =',v*50); print(np.round(x,4)); print('50f(x)=',50*f(x),' 50f(xbar)=',50*f(sym(x)))
