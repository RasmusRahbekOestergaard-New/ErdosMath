import Submission.Close.Count.Strips
import Submission.Close.Space.Capacity

/-! All six checks for the directory can be expressed before forming
bundles. Raising a letter inequality to the bundle length does not
introduce any factor depending on that length. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Count
open Close.Color Close.Join Close.Join.Sheet Close.Choose Close.Score
open Finset BOne.Mixed
open Close.Physical
variable {P A E U D : Type} {F V : D → Type} {J l : ℕ}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    [Fintype D] [∀ t, Fintype (F t)] [∀ t, Fintype (V t)]
    (B : Close.Physical.Frame J P A E U D F V)
variable [Fintype P] [Fintype A] [Fintype E]

structure LetterCosts (p a b g y N : ℕ) : Prop where
  names : Fintype.card D ≤ N
  build : sumWeight B (missingCount F) y * Space.positions P A E ≤ N * y^g
  read : sumWeight B (missingCount V) y ≤ N * y^g
  expand : sumWeight B (viewWeight B) y * (Fintype.card E * 6^a) ≤ N * p^a * y^g
  same : sumWeight B (hitWeight B true) y * (Fintype.card E * 6^a) ≤ N * p^a * y^g
  cross : sumWeight B (hitWeight B false) y * (Fintype.card E * 6^a * 2^b) ≤
    N * ((p^2)^a * p^b) * y^g

theorem assemble {p a b g y N : ℕ} (h : LetterCosts B p a b g y N) (l : ℕ) :
    Expenses (B.sheet l) p (l*a) (l*b) (l*g) y (N^l) := by
  have site : Fintype.card (High l P A × Ax l E) = Space.positions P A E ^ l :=
    Space.site_size _ _ _ _
  have low : Fintype.card (Ax l E) = Fintype.card E ^ l := by
    unfold Ax; rw [Fintype.card_fun,Fintype.card_fin]
  have step (x z : ℕ) : x^(l*z) = (x^z)^l := by rw [mul_comm l,pow_mul]
  constructor
  · unfold Ax; rw [Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_le_pow_left h.names _
  · rw [left_mass,site,mul_one,step,← mul_pow,← mul_pow]
    exact Nat.pow_le_pow_left h.build _
  · rw [right_mass,mul_one,mul_one,step,← mul_pow]
    exact Nat.pow_le_pow_left h.read _
  · rw [pass_mass,low]
    simp only [step,← mul_pow]
    exact Nat.pow_le_pow_left h.expand _
  · rw [count_mass,low]
    simp only [step,← mul_pow]
    exact Nat.pow_le_pow_left h.same _
  · rw [count_mass,low]
    simp only [step,← mul_pow]
    exact Nat.pow_le_pow_left h.cross _

theorem evaluate {p a b g y N : ℕ} (hp : 0 < p) (hy : 0 < y)
    (h : LetterCosts B p a b g y N) (l : ℕ) :
    Count.estimate (B.sheet l) p (l*a) (l*b) (l*g) y ≤ N^l :=
  (expenses_iff _ hp hy).mp (assemble B h l)

end Close.Count
