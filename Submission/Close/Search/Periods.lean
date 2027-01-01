import Submission.Close.Search.Repeat

/-! Synchronize the powers selected for different rational forms.
A common multiple is used, so no incomplete tensor bundle has to be
stored for the main table or for a score. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Search
open Word3

def Periodic (P : ℕ → Prop) := ∃ d, 0 < d ∧ ∀ k, d ∣ k → P k

namespace Periodic
variable {P Q : ℕ → Prop}

theorem and (p : Periodic P) (q : Periodic Q) : Periodic (fun k => P k ∧ Q k) := by
  obtain ⟨a,ha,e⟩ := p
  obtain ⟨b,hb,f⟩ := q
  exact ⟨a*b,Nat.mul_pos ha hb,fun k h => ⟨e k (dvd_trans (dvd_mul_right a b) h),
    f k (dvd_trans (dvd_mul_left b a) h)⟩⟩

theorem map (p : Periodic P) (f : ∀ k, 0 < k → P k → Q k) :
    Periodic (fun k => 0 < k → Q k) := by
  obtain ⟨a,h,e⟩ := p
  exact ⟨a,h,fun k d pos => f k pos (e k d)⟩

theorem obtain_one (p : Periodic P) : ∃ k, 0 < k ∧ P k := by
  obtain ⟨a,h,e⟩ := p
  exact ⟨a,h,e a (dvd_refl _)⟩

theorem both {R : Bool → ℕ → Prop} (b : ∀ i, Periodic (R i)) :
    Periodic (fun k => ∀ i, R i k) := by
  obtain ⟨a,h,e⟩ := (b false).and (b true)
  exact ⟨a,h,fun k d i => by cases i; exact (e k d).1; exact (e k d).2⟩

end Periodic

variable {A O B : Type} [Fintype A] [Fintype O] [Fintype B]
    {T : A → O → B → ℚ} {R k r : ℕ}

theorem Short.period (h : Short T R) : Periodic (fun k => Exact T k (R^k)) := by
  let x := build h
  have a : Exact T x.k (R^x.k) := ⟨x.data,x.correct⟩
  exact ⟨x.k,x.pos,fun _ d => a.transfer d⟩

theorem from_formula (hk : 0 < k) (D : Form A O B k r) (rep : D.Represents T)
    (cost : r ≤ R^k) : Short T R :=
  ⟨k,hk,Tensor.widen rep cost⟩

theorem of_factors {I : Type} [Fintype I] (D : Tensor.Factors A O B I)
    (rep : D.tensor = T) : Short T (Fintype.card I) := by
  have e := D.power_correct 1
  rw [rep] at e
  exact from_formula (Nat.zero_lt_succ _) _ e (by rw [Fintype.card_fun,Fintype.card_fin])

theorem gt {R k : ℕ} (h : 1 < R) (hk : 0 < k) : 1 < R^k :=
  lt_of_lt_of_le h (by
    simpa only [pow_one] using (Nat.pow_le_pow_right (Nat.zero_lt_of_lt h) hk))

end Close.Search
