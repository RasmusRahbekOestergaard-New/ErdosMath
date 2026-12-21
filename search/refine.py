import sweep as s
from fractions import Fraction as Q
a,b,c,l,m,x,y,z,K=s.old
def stages(dims):
 _,_,_,L,M,X,Y,Z,H=dims
 for lo in range(15,30):
  t=Q(lo+1,100)
  A=(t+Q(164,1000))/(2-t)
  i,j=[(A*b*1000000/q).__ceil__() for q in (a,c)]
  rho=min((H-L*T-M*R)/(K-l*T-m*R) for T in (Q(lo,100),t) for R in (Q(918,1000),Q(96,100)))
  rho=Q(int(rho*10**17),10**17)
  if not (rho>0 and X>=rho*x and Z>=rho*z and X*X*i+1000000*Y*Y+Z*Z*j <= rho**2*(x*x*i+1000000*y*y+z*z*j)):return
  yield lo,i,j,rho
def tighter(dt):return len(list(stages(s.schedule(dt)[0])))==15
if __name__=='__main__':
 for ppm in range(190,271):
  s.prepare(ppm)
  dt=s.search(tighter)
  print(ppm,dt,f"{s.exponent(dt):.18f}",s.outer(s.schedule(dt)[0]),flush=True)
