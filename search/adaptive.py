from boxes import *
@lru_cache(None)
def cell(n,p,q):
 u=Q(91,100)+Q(p,5*n);v=u+Q(1,5*n)
 w=Q(1,10)+Q(66*q,1000*n);h=w+Q(66,1000*n)
 S=1-h/((u+h)*(1+u));R=1-v*h/((1+v)*(1+h))
 t=1-u/((u+h)*(1+h));r=1-u*w/((1+u)*(1+w));t0=1-v/((v+w)*(1+w))
 i=b*(2+t-S-R)/(a*(2+S-t-R)); j=b*(2+t-S-R)/(c*(2+R-t-S))
 return i,j,[(T,B,K-l*T-m*B) for T,B in [(t,R),(t,r),(t0,R),(t0,r)]]
def leaves(dt,limit):
 _,_,_,L,M,X,Y,Z,H=s.schedule(dt)[0]
 def visit(n,p,q):
  i,j,pts=cell(n,p,q)
  rho=min(min((H-L*T-M*R)/den for T,R,den in pts),Q(X,x),Q(Z,z))
  if rho>0 and X*X*i+Y*Y+Z*Z*j <= rho**2*(x*x*i+y*y+z*z*j):return 1
  if n>=limit:return 0
  total=0
  for a1,b1 in [(0,1),(1,1),(0,0),(1,0)]:
   k=visit(2*n,2*p+a1,2*q+b1)
   if not k:return 0
   total+=k
  return total
 return visit(1,0,0)
if __name__=='__main__':
 for n in [16,64,256,1024,4096,16384,65536]:
  def run(p):
   s.prepare(Q(p,100));return s.search(lambda dt:leaves(dt,n))
  lo,hi=22000,22400
  while hi-lo>6:
   t=(hi-lo)//3
   if run(lo+t)<run(hi-t):hi-=t
   else:lo+=t
  dt,p=min((run(p),p) for p in range(lo,hi+1));run(p)
  print(n,p/100,dt,f'{s.exponent(dt):.18f}',s.outer(s.schedule(dt)[0]),leaves(dt,n),flush=True)
