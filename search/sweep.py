"""Run alongside audit.py in the verified 248 ppm project. Python 3.11+."""
from audit import *
def prices(name):
 return [int(x) for x in re.findall(r'\d{75,}',(SRC/f'Chord/{name}.lean').read_text())[:9]]
old=prices('Dimension')
base=prices('LocalPrice')
P=Path('CheckNumbers.lean').read_text()
D={k:int(v) for k,v in re.findall(r'private abbrev (\w+).*?:= (\d{20,})',P)}
globals().update(D)
rates=list(map(int,re.findall(r'(\d{60,})\*n',(SRC/'Phase/Bills.lean').read_text().split('def income')[1].split('variable')[0])))
row,_,sites,capacity,_,_,_,_,_,_,credit=rates
Y=read_table("Right")
weights=read_weights()
def prepare(ppm):
 global joint,cap,cr,cost,gain,width,uw,L,body,drop,tintNew,dE
 joint=[Q(0)]*8
 cost=Q(0);countH=0
 for i,W in enumerate(weights,1):
  n=7-i
  x=ppm[n] if isinstance(ppm,dict) else [Q(comb(n,j),2**n)*(1+Q(ppm,2000000)*((2*j-n)**2-n)) for j in range(n+1)]
  ns,ds,bits,ct=encode(x)
  assert all(Q(z,GRID)==q for z,q in zip(ns,x))
  cost+=W*(n-sum(a*c for a,c in zip(x,bits))/BITS)
  countH+=W*sum(a*c for a,c in zip(x,ct))/BITS
  for j,q in enumerate(x):
   for h,y in enumerate(law(Y,i)):joint[j+h]+=W*q*y
 gain=7*sum(weights)-sum(x*y for x,y in zip(joint,encode([q/sum(weights) for q in joint])[2]))/BITS
 unit=10**99
 # Round both allowances conservatively to a multiple of 10^-15.
 cap=row-((cost*10**15).__ceil__()+1)*10**84
 cr=(int(gain*10**15)-1)*10**84
 assert cost<Q(row-cap,unit) and gain>Q(cr,unit) and countH>Q(rates[5],unit)
 width=down*(tagG+shiftG)
 uw=up*(tagG+shiftG)
 L=z3692565*block
 body=z179507*block
 drop=z398081*block
 tintNew=tint-(capacity-cap)*block
 dE=2*((tint-tintNew)*k//(2*scale))
def ceil(x,y):return -(-x//y)
def schedule(dt):
 tm=time+dt*10**296
 ch=tintNew+u+tm-2
 bb=max(ceil(L+body-drop+3+u-ch,width),ceil(2*u+body-drop+2-ch,width),ceil(2*tintNew+body+2+u-ch,width),ceil(z630747*block-drop+L+2+g+u-tm,width))
 O=ceil(1+k+(z142581*block-cr*block+loss+2)*k+uw*((bb+1)*k+k),scale)
 K=(tm*k-k-1-(u-tintNew+2)*k)//scale
 a,b0,c,l,m,U,V,W,_=base
 dims=[a,b0,c,l-dE//2,m,U-dE//2,V+O-z160682,W-dE//2,K]
 return dims,bb,tm,ch,O
def test(dims,T,R,A,C):
 _,_,_,l,m,x,y,z,K=old
 _,_,_,L,M,X,Y,Z,H=dims
 rho=(H-L*T-M*R)/(K-l*T-m*R)
 return rho>0 and (X*X*A+Y*Y+Z*Z*C)<=(x*x*A+y*y+z*z*C)*rho**2
def witness(dt):
 a,b,c=old[:3]
 S=R=Q(17,18);T=Q(17,81)
 h=S+T+R-2
 A=b*(2*T-h)/(a*(2*S-h)); C=b*(2*T-h)/(c*(2*R-h))
 dims=schedule(dt)[0]
 _,_,_,l,m,x,y,z,K=dims
 assert l*T+m*R+x*R+z*S>K
 return test(dims,T,R,A,C)
def bands(dt):
 _,_,_,l,m,x,y,z,K=old
 dims=schedule(dt)[0]
 _,_,_,L,M,X,Y,Z,H=dims
 for lo,hi,A,C in [(15,20,418,312),(20,24,474,354),(24,28,533,398),(28,30,563,421)]:
  rho=min((H-L*T-M*R)/(K-l*T-m*R) for T in (Q(lo,100),Q(hi,100)) for R in (Q(918,1000),Q(1)))
  if not (rho>0 and X>=rho*x and Z>=rho*z and X*X*A+1000*Y*Y+Z*Z*C <= rho**2*(x*x*A+1000*y*y+z*z*C)):return False
 return True
def search(f):
 assert not f(-20000000) and f(20000000)
 l,h=-20000000,20000000
 while h-l>1:
  mid=(l+h)//2
  if f(mid):h=mid
  else:l=mid
 return h
# Coefficients of the homogeneous degree-15 polynomial on each cone, first variable set to 1.
from collections import defaultdict
class Poly(dict):
 def __add__(self,q):
  r=Poly(self)
  for ij,v in q.items():r[ij]=r.get(ij,0)+v
  return r
 def __sub__(self,q):return self+q*(-1)
 def __mul__(self,q):
  if isinstance(q,int):return Poly({ij:v*q for ij,v in self.items()})
  z=defaultdict(int)
  for (i,j),v in self.items():
   for (k,l),w in q.items():z[i+k,j+l]+=v*w
  return Poly(z)
 __rmul__=__mul__
 def __pow__(self,n):
  assert n==2
  return self*self
def poly(ray,dim):
 x,y,z=[Poly(zip([(0,0),(1,0),(0,1)],d)) for d in zip(*ray)]
 A,B,C,L,M,U,V,W,K=dim
 u=x+y+z;d=(y+z)*(x+z)*(x+y)
 a=u*(y+z)-y*z;b=u*(x+z)-x*z;c=u*(x+y)-x*y
 i=2*x*a;j=2*y*b;k=2*z*c;m=A*i+B*j+C*k;r=a*b*c
 g=K*d-L*u*y*(x+z)-M*u*z*(x+y)
 l=j*k*U**2*B*C+k*i*V**2*C*A+i*j*W**2*A*B
 q=2*(b*c*u**2*x*(y+z)**2*B*C+c*a*u**2*y*(x+z)**2*C*A+a*b*u**2*z*(x+y)**2*A*B)-r*(2*x*y*z)*((A+B+C)**2-2*(A*A+B*B+C*C))
 return 4*A*B*C*m*r*g**2-l*q
def outer(dim):
 rays=[ [list(map(int,vec.split(','))) for vec in re.findall(r'⟨([0-9,]+)⟩',line)] for line in (SRC/'Chord/LocalPrice.lean').read_text().splitlines() if 'cone newDims 0' in line]
 assert len(rays)==12
 return sum(min(poly(ray,dim).values())>=0 for ray in rays)

def exponent(dt): return decimal(Q(8*(schedule(dt)[2]*k+1)+2,denom))
if __name__=="__main__":
 for ppm in range(190,230):
  prepare(ppm)
  dt=search(bands)
  print(ppm,dt,search(witness),f"{exponent(dt):.18f}",outer(schedule(dt)[0]),flush=True)
