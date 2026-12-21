from shrink import *
from adaptive import cell
def conesizes(sz):
 def shift(v,n):
  return [o+(u-o)*n//100 for o,u in zip(origin,v)] if max(v)>10 else v
 return [[shift(v,sz[k//2 if i==0 and k%2==0 else (k//2+1)%6]) for i,v in enumerate(ray)] for k,ray in enumerate(rays)]
def checksz(sz,dims):
 return ''.join('+' if min(s.poly(ray,dims).values())>=0 else '-' for ray in conesizes(sz))
if __name__=='__main__':
 s.prepare(Q(22223,100))
 for p in range(100,49,-5):
  print(p,checksz([p]*6,s.schedule(-3100000)[0]))
