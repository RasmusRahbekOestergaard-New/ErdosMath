from refine import *
import re
rays=[[list(map(int,vec.split(','))) for vec in re.findall(r'⟨([0-9,]+)⟩',line)] for line in (s.SRC/'Chord/LocalPrice.lean').read_text().splitlines() if 'cone newDims 0' in line]
origin=[100455442,12816080,100000000]
def scale(v,d):
 return [o+(u-o)//d for o,u in zip(origin,v)] if max(v)>10 else v
def check(dims,d):
 return [min(s.poly([scale(v,d) for v in ray],dims).values())>=0 for ray in rays]
if __name__=='__main__':
 s.prepare(220)
 for d in [2,5,10,20,50,100,200,500,1000,2000,5000,10000]:
  print(d, ''.join('+' if v else '-' for v in check(s.schedule(-3600000)[0],d)),flush=True)
