import Submission.Close.Orbit.Bills

/-! End of the physical construction. The rank-independent result
below returns actual boards and flags for arbitrarily large prime
fields and compatible widths. The final implication consumes the
five rational rank decompositions at their own positive powers. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Construction
open Close.Physical Close.Space Close.Placement Close.Orbit
open Close.Histogram.Rates

variable {p a l J k : ℕ} [Fact p.Prime]

structure Block (p a : ℕ) [Fact p.Prime] where
  field : Long p
  positive : 0 < a
  move : Motion (Shift p a) (Tags p a) (Sites p a) Plane
  design : Design (Tags p a) p a
  chain : ℕ → AddSubgroup (Shift p a)
  counts : design.Counts move boundary
  flag : design.Good move chain

theorem exists_block (hp : Long p) (N : ℕ) :
    ∃ a, N ≤ a ∧ Nonempty (Block p a) := by
  obtain ⟨a,large,ha,hs,L,μ,b⟩ := arbitrarily_large hp N
  obtain ⟨d,hd⟩ := Placement.build L μ hp.wide ha hs b
  obtain ⟨gen,u⟩ := d.select (motion μ) hp.wide ha hd
  exact ⟨a,large,⟨⟨hp,ha,motion μ,d,gen,hd,u⟩⟩⟩

theorem unbounded (P N : ℕ) :
    ∃ p, P ≤ p ∧ ∃ hp : Fact p.Prime, ∃ a, N ≤ a ∧ Nonempty (@Block p a hp) := by
  obtain ⟨q,h,hq,hl⟩ := Orbit.prime P
  letI : Fact q.Prime := ⟨hq⟩
  exact ⟨q,h,inferInstance,exists_block hl N⟩

namespace Block
variable (B : Block p a)

include B in
theorem layers : Layers p a height := layer_fit B.field.wide B.positive

theorem runs (hl : height ≤ l) (s : ℕ) :
    ∃ k, 0 < k ∧ B.design.Built B.move B.chain l k height (l*boundary)
      (Design.span_pos p a l) s :=
  B.design.build B.move B.chain B.field.wide.space B.layers
    (alphabet p a l B.positive (height_pos.trans_le hl)) height_pos
    (Design.span_pos p a l) (Nat.mul_pos (height_pos.trans_le hl) boundary_pos) s

theorem timed (hl : height ≤ l)
    (r : B.design.SmallPowers B.move B.chain l) :
    ∃ k, 0 < k ∧ ∀ u, Design.Timed (p := p) (a := a) l k u race := by
  obtain ⟨s,h⟩ := B.design.reaches B.move B.chain r
  exact B.design.table B.move B.chain B.field.wide B.positive hl B.counts B.flag (h s le_rfl)

end Block
end Close.Construction
