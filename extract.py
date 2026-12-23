from pathlib import Path
import re
def read(n):return Path('Submission/Chord/'+n+'.lean').read_text()
E=read('Expand').splitlines()
def part(i,j):return '\n'.join(E[i-1:j])+'\n'
P=read('LocalPrice')
A=read('Adaptive')
common='''/- Extracted numerical checks from Submission/Chord, Apache 2.0. See NOTICE. -/
import Std
set_option maxHeartbeats 15000000
set_option maxRecDepth 50000
structure Ray where
  x : Nat
  y : Nat
  z : Nat
''' + read('Rates').split('structure Sound')[0].split('SpectralBooks')[1]+'\n'+re.search('def newDims .*',P)[0]+'\n'
common=common.replace('ℕ','Nat').replace('ℤ','Int')
cones=common+part(17,28)+part(69,81)+part(113,129)+part(152,161)+'end Ex\n'+part(185,188)+part(194,194)+part(210,218)+'end Ex\nopen Ex\n'+part(276,293)+part(318,322)
rays=re.findall(r'private theorem (\w+) : cone newDims 0 (.*?) := *\n  Expand.cone_of',P+'\n'+A)
assert len(rays)==17
for name,r in rays:
 cones+=f'theorem {name} : ok (coneEx newDims 0 {r}).slice.expand = true := by decide +kernel\n#print axioms {name}\n'
Path('CheckCones.lean').write_text(cones.replace('ℕ','Nat').replace('ℤ','Int'))
valid=A[A.index('(u v w h a c ρ : F)'):A.index('theorem validCast')].replace(': F)',': Rat)').replace(':F)',':Rat)')
tree=common+re.search('def dims .*',read('Dimension'))[0]+'\ndef Valid '+valid+'''
inductive Rect : Rat → Rat → Rat → Rat → Prop where
  | rectLeaf {u v w h : Rat} (a c ρ : Rat) (e : Valid u v w h a c ρ) : Rect u v w h
  | aboveRect {u v w h : Rat} (e : 103*(10000*v-9132) ≤ 1048*(10000*w-1363)) : Rect u v w h
  | rectSplitX {u v w h : Rat} (m : Rat) (a : Rect u m w h) (b : Rect m v w h) : Rect u v w h
  | rectSplitY {u v w h : Rat} (m : Rat) (a : Rect u v w m) (b : Rect u v m h) : Rect u v w h
open Rect
''' + A[A.index('private theorem boxProof0'):A.index('theorem zoneOfCell')]+'#print axioms boxProof3360\n'
Path('CheckTree.lean').write_text(tree)
