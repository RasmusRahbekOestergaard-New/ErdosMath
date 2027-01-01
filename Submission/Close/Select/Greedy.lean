import Submission.Close.Select.Average

/-! Iterate the first passing menu entry, the same order as the RAM
implementation. The inequalities remain valid at length zero. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Choose
open Close.Color Close.Join Close.Join.Sheet Close.Score Word3 Word3.Rank Finset
open BOne.MenuCode

variable {p n s : ℕ} [Fact p.Prime]

abbrev Test (p n s : ℕ) := Plan p n s → Fin s → Candidate p n → Bool

def walk (test : Test p n s) : ℕ → Plan p n s
  | 0 => fun _ => (0,0)
  | k+1 =>
    let v := walk test k
    if h : k < s then Function.update v ⟨k,h⟩ (pick (test v ⟨k,h⟩)) else v

theorem advance (t : Test p n s) (i : Fin s) :
    walk t (i.val+1) = Function.update (walk t i.val) i (pick (t (walk t i.val) i)) := by
  rw [walk]
  simp only [dif_pos i.isLt]

theorem decay (t : Test p n s) (f : Plan p n s → ℕ → ℕ) (q c : ℕ)
    (ok : ∀ w i, f (Function.update w i (pick (t w i))) (i.val+1)*q ≤ c*f w i.val) :
    f (walk t s) s * q^s ≤ c^s * f (walk t 0) 0 := by
  suffices h : ∀ k ≤ s, f (walk t k) k * q^k ≤ c^k * f (walk t 0) 0 from h _ le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    let i : Fin s := ⟨k,hk⟩
    have a : f (walk t (k+1)) (k+1)*q ≤ c*f (walk t k) k := by
      rw [advance t i]
      exact ok _ i
    rw [pow_succ' q,pow_succ' c,← mul_assoc,mul_assoc c]
    exact (Nat.mul_le_mul_right _ a).trans (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (ih (by omega)))

namespace Coordinates
variable {p d h a b : ℕ} [Fact p.Prime] {H E U W : Type}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    (B : Coordinates p h a b H E U W)
    (L : Grid d H E U W)
    (u : Front p d h a) (v : Back p d h b)
variable {D : Type} {F V : D → Type} {J l : ℕ}
    (S : Sheet l J H E U D F V) (T : ℕ)
variable [Fintype D] [Fintype E] [∀ t, Fintype (F t)] [∀ t, Fintype (V t)]

def passFront (i : Fin (d*a)) (q : Candidate p (d*h)) :=
  let z := Function.update u i q
  B.frontY L z S T (i.val+1)*p ≤ 6*B.frontY L u S T i.val ∧
  B.frontX L z S T true (i.val+1)*p ≤ 6*B.frontX L u S T true i.val ∧
  B.frontX L z S T false (i.val+1)*p^2 ≤ 6*B.frontX L u S T false i.val

def testFront : Test p (d*h) (d*a) := fun w i q => decide (B.passFront L w S T i q)

def passBack (i : Fin (d*b)) (q : Candidate p (d*h)) :=
  B.tailX L u (Function.update v i q) S T false (i.val+1)*p ≤ 2*B.tailX L u v S T false i.val

def testBack : Test p (d*h) (d*b) := fun w i q => decide (B.passBack L u w S T i q)

theorem front_chosen (i : Fin (d*a)) :
    B.passFront L u S T i (pick (B.testFront L S T u i)) := by
  apply of_decide_eq_true
  apply passes (B.testFront L S T u i)
  obtain ⟨q,h⟩ := simultaneous (B.frontY_mean L u S T i)
    (B.frontX_mean L u S T true i) (B.frontX_mean L u S T false i)
  exact ⟨q,decide_eq_true h⟩

theorem back_chosen (i : Fin (d*b)) :
    B.passBack L u v S T i (pick (B.testBack L u S T v i)) := by
  apply of_decide_eq_true
  apply passes (B.testBack L u S T v i)
  obtain ⟨q,h⟩ := one_choice (B.tailX_mean L u v S T i)
  exact ⟨q,decide_eq_true h⟩

def chooseFront := walk (B.testFront L S T) (d*a)
def chooseBack := walk (B.testBack L u S T) (d*b)
def selected := B.shifted L (B.chooseFront L S T) (B.chooseBack L (B.chooseFront L S T) S T)

theorem selected_correct (z : Position d H E) (y : Ax d H) :
    (B.selected L S T).answer z y = L.answer z y :=
  B.same_answer L _ _ z y

end Coordinates
end Close.Choose
