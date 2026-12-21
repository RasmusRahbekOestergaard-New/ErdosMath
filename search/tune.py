from opt import *
def corner(u,h):
 S=1-h/((u+h)*(1+u));R=1-u*h/((1+u)*(1+h));T=1-u/((u+h)*(1+h))
 i=b*(2+T-S-R)/(a*(2+S-T-R));j=b*(2+T-S-R)/(c*(2+R-T-S))
 return lambda dt:s.test(s.schedule(dt)[0],T,R,i,j)
if __name__=='__main__':
 s.prepare(Q(22223,100))
 for p in (66,67,68,69,70,71,72,73,74,75):
  sz=[100,100,100,55,50,p]
  print(p,checksz(sz,s.schedule(-3400000)[0]))
 for h in [166,160,155,154,153,152,150,148,145,140,135,130]:
  print(h,s.search(corner(Q(91,100),Q(h,1000))))
