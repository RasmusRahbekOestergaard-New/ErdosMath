from tilt import *
for name in ['uniform parameter','separate laws']:
 if name=='separate laws': optimize(.362)
 else:s.prepare(220)
 print(name, 'row loss',float(s.cost),'joint saving',float(s.gain))
 for X,Y in [(10152,1361),(10172,1363)]:
  pts=[[9132,Y,10000],[X,1466,10000],[9132,1466,10000]]
  A,B,C=pts;M=[a+b for a,b in zip(A,B)]
  d=s.schedule(-3337000)[0]
  def good(ray):return min(s.poly(ray,d).values())>=0
  checks=[good(ray) for ray in [pts,[A,M,C],[M,B,C]]]
  vals=[s.search(corner(Q(9132*40+k*(X-9132),400000),Q(Y*40+k*(1466-Y),400000))) for k in range(41)]
  print('endpoints',X,Y,'whole left right',checks,'worst sampled delta',max(vals),'sample index',vals.index(max(vals)))
