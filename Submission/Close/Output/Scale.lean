import Submission.Close.Flags.Totals

/-! Tie the displacement length, the block height and the actual
number of physical labels to the dimensions of the finite rank problem.
The factor two for spill segments is paid before tensor powers. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Space
open Close.Physical Close.Flags Close.Flags.Kind Close.Output
open BOne.Flag Finset

def spanWidth (p a l : ℕ) := cost p (a*l) 1315943939979000000
def headWidth (p a l : ℕ) := cost p (a*l) 362954062000000000

structure Sizes (p a J g y : ℕ) : Prop where
  length : cost p a 376826833936000000 ≤ y^J
  cut : y^g ≤ cost p a 185363887001000000
  one : y ≤ cost p a 1000000

theorem packed (p a l z : ℕ) : cost p a z ^ l = cost p (a*l) z := by
  rw [cost,cost,← pow_mul,mul_assoc]

theorem twice {p : ℕ} [Fact p.Prime] {a i j : ℕ} (ha : 0 < a) (h : i < j) :
    cost p a i + cost p a i ≤ cost p a j := by
  have e : 2 ≤ cost p a 1 := (show 2 ≤ p from (Fact.out : p.Prime).one_lt).trans
    (show p ≤ p^(1*a) by rw [one_mul]; simpa only [pow_one] using
      Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show 1 ≤ a from ha))
  rw [← two_mul]
  apply (Nat.mul_le_mul_right _ e).trans
  rw [product]
  exact raise a (by omega)

theorem head_size (p a l : ℕ) [Fact p.Prime] :
    Fintype.card (anchor p a)^l = headWidth p a l := by
  simp only [anchor,Tensor.Transform.Digits,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    headWidth,cost,← pow_mul,mul_assoc]

namespace Design
variable {T V : Type} [AddCommGroup T] [Fintype T] [AddCommGroup V] [Fintype V]
    {p a l J g c : ℕ} [Fact p.Prime]
    (μ : Motion (Grid V J) T (Boxes (multiplicity p a)) Plane) (d : Design T p a)

theorem orbits (ha : 0 < a) (counts : d.Counts μ g) (s : Sizes p a J g (Fintype.card V)) :
    Output.count (d.plane μ) μ ≤ cost p a 1493534114975000000 := by
  have e : Flags.sum (d.plane μ) μ Kind.views ≤
      cost p a 1493534114974000000 * cost p a 376826833936000000 := by
    rw [product]
    exact counts.views
  have less := Flags.orbit_cost (d.plane μ) μ s.length e counts.holes
  apply less.trans
  apply le_trans _ (twice (i := 1493534114974000000) ha (by decide))
  exact Nat.add_le_add le_rfl (raise a (by decide))

def used (l J g y : ℕ) :=
  J^l * ((Output.count (d.plane μ) μ)^l * y^(l*g+l+J))

theorem occupied (ha : 0 < a) (hl : J ≤ l) (layers : Layers p a J)
    (counts : d.Counts μ g) (s : Sizes p a J g (Fintype.card V)) :
    d.used μ l J g (Fintype.card V) ≤ headWidth p a l * spanWidth p a l := by
  let y := Fintype.card V
  have e : y^(l*g+l+J) ≤ (y^g*y*y)^l := by
    rw [← pow_succ,← pow_succ,← pow_mul]
    apply Nat.pow_le_pow_right Fintype.card_pos
    rw [Nat.mul_comm (g+1+1)]
    simp only [mul_add,mul_one]
    omega
  have a₀ : J ≤ cost p a 100 := (Nat.le_succ J).trans layers
  have b := (d.orbits μ ha counts s)
  have f := Nat.mul_le_mul (Nat.mul_le_mul s.cut s.one) s.one
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left a₀ l)
    (Nat.mul_le_mul (Nat.pow_le_pow_left b l) (e.trans (Nat.pow_le_pow_left f l)))).trans ?_
  simp only [← mul_pow,product,packed,headWidth,spanWidth]
  exact raise _ (by decide)

theorem segment_bound (ha : 0 < a) (hl : J ≤ l) (layers : Layers p a J)
    (counts : d.Counts μ g) (s : Sizes p a J g (Fintype.card V)) :
    d.segments μ l J (l*g) (spanWidth p a l) (Fintype.card V) ≤ 2 * headWidth p a l := by
  unfold segments
  rw [head_size,two_mul]
  apply Nat.add_le_add _ le_rfl
  have pos : 0 < spanWidth p a l := pow_pos (Fact.out : p.Prime).pos _
  exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans
    (d.occupied μ ha hl layers counts s)) pos

theorem letter_bound (ha : 0 < a) (hj : 0 < J) (hl : J ≤ l) (layers : Layers p a J)
    (counts : d.Counts μ g) (s : Sizes p a J g (Fintype.card V)) :
    d.letters μ l J (l*g) (spanWidth p a l) (Fintype.card V) ≤ coreLimit p a l := by
  unfold letters
  rw [head_size]
  apply (Nat.add_le_add (d.occupied μ ha hl layers counts s) le_rfl).trans
  rw [headWidth,spanWidth,product,coreLimit,mul_assoc 1684996155000000000]
  exact twice (j := 1684996155000000000) (Nat.mul_pos ha (hj.trans_le hl)) (by decide)

end Design
end Close.Space
