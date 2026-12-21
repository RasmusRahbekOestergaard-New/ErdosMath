from beanCells import *
from tilt import optimize
table=optimize(.362)
_,_,_,L,M,X,Y,Z,H=s.schedule(-3337000)[0]
def params(u,v,w,h):
 S=1-h/((u+h)*(1+u));R=1-v*h/((1+v)*(1+h))
 t=1-u/((u+h)*(1+h));r=1-u*w/((1+u)*(1+w));t0=1-v/((v+w)*(1+w))
 i=b*(2+t-S-R)/(a*(2+S-t-R)); j=b*(2+t-S-R)/(c*(2+R-t-S))
 rho=(H-L*t0-M*r)/(K-l*t0-m*r)
 rho=Q(int(rho*10**23),10**23)
 if X*X*i+Y*Y+Z*Z*j <= rho**2*(x*x*i+y*y+z*z*j):
  assert L<=rho*l and M>=rho*m and a*i<=b and c*j<=b and X>=rho*x and Z>=rho*z
  return i,j,rho
def line(x):return (Q(1363)+Q(103,1040)*(10000*x-9132))/10000
def count(u,v,w,h,beta):
 if line(v)<=w:return (0,1)
 if params(u,v,w,h):return (1,0)
 if h>line(v):return add((0,1),count(u,v,w,line(v),beta))
 if h-w>beta*(v-u):
  m=(w+h)/2
  return add(count(u,v,w,m,beta),count(u,v,m,h,beta))
 m=(u+v)/2
 return add(count(u,m,w,h,beta),count(m,v,w,h,beta))
def add(p,q):return p[0]+q[0],p[1]+q[1]
if __name__=='__main__':
 for beta in [.02,.04,.055,.07,.09,.11,.15,.19,.23,.26,.4,.6]:
  print(beta,count(*limits(1,0,0),beta),flush=True)
