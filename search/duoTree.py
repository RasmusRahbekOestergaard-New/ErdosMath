from smart import *
from pathlib import Path
def fmt(t):return f'({t.numerator}/{t.denominator})'
parts=[]
def visit(u,v,w,h):
 if line(v)<=w:
  code="aboveRect (by decide +kernel)"
 elif cert:=params(u,v,w,h):
  i,j,r=cert
  code=f'rectLeaf {fmt(i)} {fmt(j)} {fmt(r)} (by unfold Valid; dsimp only; decide +kernel)'
 elif h>line(v) or h-w>Q(19,100)*(v-u):
  m=line(v) if h>line(v) else (w+h)/2
  code=f'rectSplitY {fmt(m)} {visit(u,v,w,m)} {visit(u,v,m,h)}'
 else:
  m=(u+v)/2
  code=f'rectSplitX {fmt(m)} {visit(u,m,w,h)} {visit(m,v,w,h)}'
 name=f'boxProof{len(parts)}'
 parts.append(f'private theorem {name} : Rect {fmt(u)} {fmt(v)} {fmt(w)} {fmt(h)} :=\n  {code}\n')
 return name
root=visit(*limits(1,0,0))
print(root)
Path('sample').write_text(parts[0])
Path('allboxes').write_text('\n'.join(parts))
folder=Path('duo/Submission/Chord')
(folder/'Adaptive.lean').write_text(Path('duoGeom').read_text()+'\n'.join(parts)+f"""
theorem zoneOfCell {{x y : ℝ}} (h : central.holds x y) (below : underLine x y) :
    centralZone (sides x y 1) (sides y 1 x) (sides 1 x y) := by
  norm_num [central,Cell.holds,coord] at h
  obtain ⟨hl,hr,hd,ht⟩ := h
  apply {root} x y <;> norm_num <;> assumption
#print axioms zoneOfCell
end Boost.Chord.Mirror
""")
t=Path('Submission/Chord/Retune.lean').read_text()
t="""/- Transfer from the adaptive certificate for row-specific distributions. -/
import Submission.Chord.Adaptive
noncomputable section
namespace Boost.Chord.Mirror
set_option maxHeartbeats 6000000

"""+t[t.index('private def Corner'):]
t=t[:t.index('  obtain ⟨sl,rl')]+'''  obtain ⟨a0,c0,r0,hr0,corner0,room0,ia0,ic0⟩ := hz
'''+t[t.index('  right\n  have fit'):]
t=t[:t.index('  by_cases cut0')]+'''  exact ⟨r0,hr0,fit a0 c0 r0 hr0 corner0 room0 ia0 ic0⟩
'''+t[t.index('#print axioms localTransfer'):]
(folder/'Retune.lean').write_text(t)

t=t.replace('  rcases outside x y z hx hy hz with h | h','''  have choice : (central.holds (x/z) (y/z) ∧ underLine (x/z) (y/z)) ∨ 0 ≤ poly newDims 0 x y z := by
    rcases outside x y z hx hy hz with h | h
    · by_cases b : underLine (x/z) (y/z)
      · exact Or.inl ⟨h,b⟩
      · exact Or.inr (triangle hz h b)
    · exact Or.inr (by simpa using h)
  rcases choice with ⟨h,b⟩ | h''').replace('zoneOfCell h,coupon','zoneOfCell h b,coupon')
(folder/'Retune.lean').write_text(t)
