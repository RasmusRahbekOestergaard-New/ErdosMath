import Submission.Close.Flags.Physical
import Submission.Close.Output.End

/-! A finite set of pre-flag counts for the nine-site board.
Arithmetic slack is given by exact natural powers. The exponents below
are multiplied by a, in units of 10^-18 relative to the position size. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Space
open Close.Physical Close.Flags Close.Flags.Kind Close.Output
open BOne.Flag Finset

def cost (p a z : ℕ) := p^(z*a)

theorem product (p a z w : ℕ) : cost p a z * cost p a w = cost p a (z+w) := by
  rw [cost,cost,cost,← pow_add,add_mul]

theorem raise {p : ℕ} [Fact p.Prime] {z w : ℕ} (a : ℕ) (h : z ≤ w) :
    cost p a z ≤ cost p a w :=
  Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.mul_le_mul_right a h)

theorem charged {p a J : ℕ} [Fact p.Prime] (ha : 0 < a) (hl : Layers p a J) :
    5*(J+2) ≤ cost p a 110 := by
  have hp := (Fact.out : p.Prime).one_lt
  have e : 10 ≤ p^(10*a) := by
    have h : 10 < 2^10 := by decide
    exact h.le.trans ((Nat.pow_le_pow_left hp 10).trans
      (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hp) (Nat.le_mul_of_pos_right _ ha)))
  calc
    _ ≤ 10*(J+1) := by omega
    _ ≤ p^(10*a) * p^(100*a) := Nat.mul_le_mul e hl
    _ = _ := product _ _ 10 100

theorem loss {p : ℕ} [Fact p.Prime] (h : Wide p) (a : ℕ) :
    6^(247186875806000000*a) ≤ cost p a 1000000 ∧
    2^(129639958131000000*a) ≤ cost p a 1000000 :=
  ⟨small_exp h (by decide : 6 ≤ 2^3) (by omega),
   small_exp h (by decide : 2 ≤ 2^1) (by omega)⟩

theorem low_size (p a : ℕ) [Fact p.Prime] :
    Fintype.card (low p a) = cost p a 376826833937000000 := by
  simp only [low,Tensor.Transform.Digits,Fintype.card_fun,Fintype.card_fin,ZMod.card,cost]

namespace Design
variable {T V : Type} [AddCommGroup T] [Fintype T] [AddCommGroup V] [Fintype V]
    {p a l J g c : ℕ} [Fact p.Prime]
    (μ : Motion (Grid V J) T (Boxes (multiplicity p a)) Plane) (d : Design T p a)

/-- These are raw counts. They include repeated representations and all
tagged displacement batches, plus the exact number of exceptions. -/
structure Counts (g : ℕ) : Prop where
  names : Fintype.card ((d.plane μ).Mode (Grid V J)) ≤ unitLimit p a
  holes : Flags.sum (d.plane μ) μ Kind.holes ≤ cost p a 920000000000000000
  views : Flags.sum (d.plane μ) μ Kind.views ≤ cost p a 1870360948910000000
  pass : Flags.sum (d.plane μ) μ qualified ≤ cost p a 1870360042009000000
  equal : Flags.sum (d.plane μ) μ coincident ≤ cost p a 1870360042009000000
  full : Flags.sum (d.plane μ) μ joint ≤ cost p a 2247186875946000000
  cutoff : cost p a 185363886900000000 ≤ Fintype.card V^g

variable {gen : ℕ → AddSubgroup (Grid V J)}

theorem bill (good : Good (d.plane μ) μ gen) (ha : 0 < a) (hl : Layers p a J)
    (i : Kind) {z : ℕ} (h : Flags.sum (d.plane μ) μ i ≤ cost p a z) :
    Count.sumWeight ((d.plane μ).total μ gen J) (Flags.charge (d.plane μ) μ gen i)
      (Fintype.card V) ≤ cost p a (110+z) := by
  apply (good.2 i).trans
  rw [← mul_assoc]
  exact (Nat.mul_le_mul (charged ha hl) h).trans_eq (product ..)

end Design
end Close.Space
