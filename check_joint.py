"""Scalar checks for the 1.814636116 patch against luce442 commit 987ed7abddd8d01bc0e2fe80edc537b3b5a8c904."""
from fractions import Fraction as F
a,b=F('.362954062')/2,F('.624013709743')/2
u=F('1.247186875806')-a-b
v,w=u+a,F('1.678898001972')-a
p,q=F('.8703933117307'),F('1.4953179957411')
nu,xi=F('.5872434'),F('1.0952361')
s=xi*a
assert min(u,v,w,s)>0 and min(p,q)>=F(1,2)+s
assert v>p and w>q and ((v*v+w*w-u*u)/2-p*q)**2<=(v*v-p*p)*(w*w-q*q)
V,C=F('.75370298993451'),F('1.29898259604952')
assert v*v-2*p*s+s*s<=V*V and w*w-2*q*s+s*s<=C*C
res=b-nu*a
A,B=u+res,V+res
assert res>0 and A==F('.9591386560996546') and B==F('.9591386560996646')
assert 0<A<=B<=C and C*C<2*B*B
assert 0<nu<=1<=xi and xi<(1+xi)*nu
M=1+xi+((1+xi)*nu-xi)**2/(4*xi*nu)
i,j,k=18253935000000,9787390000000,10719502852779
assert min(i,j,k)>0 and F(k,i)==nu and F(k,j)==xi
assert M==F((i+j+k)**2,4*i*j)
ceil=F('.381526201437')
tight=F('1.684996154')
assert a*M<ceil<tight<F('1.684996155')
assert 4*B**4<(tight-ceil)**2*(4*B*B-C*C)
z=1684996154999999700
core=1684996155000000000
assert tight*1000000000010000000<z and z+200<core
assert 362954062000000000+1315943939979000000<core
joint=1814636113132000000
assert 10**18+623174696277073103<=joint==core+129639958132000000
time=1814636113500000000
assert joint+100<=time
cut=185363886900000000
low,front,tail=376826833937000000,247186875806000000,129639958131000000
fees=[920000000000000000+10**18,1870360948910000000,
      1870360042009000000+low+10**6-front,
      2247186875946000000+low+2*10**6-2*front-tail]
assert max(fees)+110-cut<=time
gross=1814636113509000000
assert gross==time+10**6+2*4000000
elapsed=F(181463611360,10**11)
target=F(1814636116,10**9)
assert F(time,10**18)==F(18146361135,10**10)<F(gross,999999999996000000)<=elapsed<target
boundary=185363887000
assert 42608227600<boundary<376826833937
assert cut+1<=10**6*boundary<=185363887001000000
assert 100+1493534114975000000+185363887001000000+2*10**6<=362954062000000000+1315943939979000000
raw,removed,saving=map(F,('1.870360948909','.185363887','.000000907'))
lo,fr,ta=[F(t,10**18) for t in (low,front,tail)]
internal=F(time,10**18)
assert max(F('1.684996155')+ta,raw-removed-saving+lo-fr,
           raw+(lo-removed)-saving+lo-2*fr-ta)<internal
assert internal+F(13,10**10)<target<F('1.815')
assert F(1315943939972,10**12)+2*a==F('1.678898001972')==raw-lo+removed
assert 1315943939979000000<=1315943939972*1000000000010000000//10**12
print('Core plus tail',float(F(joint,10**18)))
print('Enumeration',float(F(max(fees)+110-cut,10**18)))
print('Scalar checks passed. Candidate',float(target),'gain over prior candidate',float(F('1.815042')-target))
