from refine import *
from functools import lru_cache
@lru_cache(None)
def boxes(nx,ny):
 out=[]
 for p in range(nx):
  for q in range(ny):
   u=Q(91,100)+Q(p,5*nx);v=u+Q(1,5*nx)
   w=Q(1,10)+Q(66*q,1000*ny);h=w+Q(66,1000*ny)
   S=1-h/((u+h)*(1+u));R=1-v*h/((1+v)*(1+h))
   t=1-u/((u+h)*(1+h));r=1-u*w/((1+u)*(1+w));t0=1-v/((v+w)*(1+w))
   i=b*(2+t-S-R)/(a*(2+S-t-R)); j=b*(2+t-S-R)/(c*(2+R-t-S))
   out.append((i,j,[(T,B,K-l*T-m*B) for T in (t0,t) for B in (R,r)]))
 return out[::-1]
def ok(dt,nx,ny):
 _,_,_,L,M,X,Y,Z,H=s.schedule(dt)[0]
 for i,j,pts in boxes(nx,ny):
  rho=min((H-L*T-M*R)/den for T,R,den in pts)
  rho=min(rho,Q(X,x),Q(Z,z))
  if not (rho>0 and X>=rho*x and Z>=rho*z and X*X*i+Y*Y+Z*Z*j <= rho**2*(x*x*i+y*y+z*z*j)):return False
 return True
if __name__=='__main__':
 for nx,ny in [(1,1),(2,2),(4,4),(8,8),(16,16)]:
  def run(p):
   s.prepare(Q(p,100));return s.search(lambda dt:ok(dt,nx,ny))
  left,r=21000,23000
  while r-left>6:
   t=(r-left)//3
   if run(left+t)<run(r-t):r-=t
   else:left+=t
  dt,p=min((run(p),p) for p in range(left,r+1));run(p)
  print(nx,ny,p/100,dt,f'{s.exponent(dt):.18f}',s.outer(s.schedule(dt)[0]),flush=True)
