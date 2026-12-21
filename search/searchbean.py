from tune import *
from functools import lru_cache
sz=[300,100,100,52,49,49]
def limits(n,p,q):
 u=Q(9132,10000)+Q(3914*p,10000*n);v=u+Q(3914,10000*n)
 w=Q(1025,10000)+Q(441*q,10000*n);h=w+Q(441,10000*n)
 return u,v,w,h
if __name__=='__main__':
 for p in range(210,231):
  s.prepare(p)
  dt=s.search(corner(Q(9132,10000),Q(1466,10000)))
  print(p,dt,f'{s.exponent(dt):.18f}',checksz(sz,s.schedule(dt)[0]))
 for ray in conesizes(sz)[::2]:print(ray[0],ray[0][0]/ray[0][2],ray[0][1]/ray[0][2])
