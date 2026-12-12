import sys, numpy as np
sys.path.insert(0,'../search')
from template_opt import Template, ascend
# Grotzsch: u0..u4 = 0..4, w0..w4 = 5..9, z = 10
G=[(i,(i+1)%5) for i in range(5)]+[(5+i,(i-1)%5) for i in range(5)]+[(5+i,(i+1)%5) for i in range(5)]+[(5+i,10) for i in range(5)]
T=Template(11,G)
Z=10
def restricted(x, mode):
    vals,t,D = T.pieces(x)
    S=T.S
    if mode=='E':   # Z not used at all: z notin S and partial p != z
        mask = (S[:,Z]==0)[:,None] & (np.arange(11)!=Z)[None,:]
    else:           # Z fully inside S
        mask = (S[:,Z]==1)[:,None] & np.ones(11,bool)[None,:]
    return np.where(mask, vals, np.inf).min()
def g(x): return 0.0 if x[Z] >= 0.5 else min(restricted(x,"E"), restricted(x,"I"))
rng=np.random.default_rng(0)
best=0
for k in range(20000):
    x=rng.dirichlet(np.ones(11)*rng.choice([0.2,0.5,1,3])); v=g(x)
    if v>best: best=v; bx=x
print('random max 50*min(E,I) =', best*50)
# adversarial: hill-climb g with random perturbations from best points and near C5
def climb(x, steps=3000, s=0.02):
    v=g(x)
    for i in range(steps):
        y=np.clip(x+rng.normal(0,s,11)*(rng.random(11)<0.4),0,None); y/=y.sum()
        w=g(y)
        if w>v: x,v=y,w
        if i%500==499: s*=0.6
    return x,v
c5=np.r_[np.ones(5)/5,np.zeros(6)]
res=[]
for trial in range(40):
    x0 = bx if trial==0 else ((1-e)*c5+e*rng.dirichlet(np.ones(11)) if (e:=rng.choice([0.01,0.05,0.2]))<0.5 and trial%2 else rng.dirichlet(np.ones(11)))
    x,v=climb(x0); res.append((v,x))
v,x=max(res,key=lambda r:r[0])
print('adversarial max 50*min(E,I) =', v*50); print(np.round(x,4))
print('true 50*f there =', T.f(x)[0]*50)
