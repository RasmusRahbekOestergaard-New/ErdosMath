import Submission.Close.Cover.Execute

/-! Termination and exact decision for the sequence of grids.
Grids may overlap. Their nonnegative scores are used only to decide
existence, so there is no division by the number of appearances. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Outer.Tables Word3.Rank Finset
namespace Cover

namespace Walk
variable {p n s b B t : ℕ} [Fact p.Prime]
    (x : Fin n → Dig p (s+1)) (r : Plan p (s+1) b)

def request (i j k : Fin n) :=
  i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ∃ q : Carry.Pattern s, x i+x j+x k = Digit.aim p q

def yes := ∃ i j k, request x i j k

def singleGrid := ∑ q : Carry.Pattern s, Bin.score x r (Digit.aim p q)

theorem grid_nonneg : 0 ≤ singleGrid x r :=
  sum_nonneg fun _ _ => Bin.score_nonneg _ _ _

theorem grid_positive :
    0 < singleGrid x r ↔ ∃ i j k, request x i j k ∧ covers x r i j k := by
  unfold singleGrid
  rw [exists_pos (fun _ => Bin.score_nonneg _ _ _)]
  simp_rw [Bin.score_pos]
  constructor
  · rintro ⟨q,i,j,k,a,b,c,h,e⟩
    exact ⟨i,j,k,⟨a,b,c,q,e⟩,h⟩
  · rintro ⟨i,j,k,⟨a,b,c,q,e⟩,h⟩
    exact ⟨q,i,j,k,a,b,c,h,e⟩

def visit (b B : ℕ) : ℕ → (Fin n → ℕ) → ℤ
  | 0, _ => 0
  | t+1, w => singleGrid x (pick x b w) + visit b B t (advance x b B w)

theorem nonneg (b B t : ℕ) (w : Fin n → ℕ) : 0 ≤ visit x b B t w := by
  induction t generalizing w with
  | zero => exact le_rfl
  | succ t ih => rw [visit]; exact add_nonneg (grid_nonneg _ _) (ih _)

theorem sound (b B t : ℕ) (w : Fin n → ℕ) (h : 0 < visit x b B t w) : yes x := by
  induction t generalizing w with
  | zero => exact (lt_irrefl (0:ℤ) h).elim
  | succ t ih =>
    rw [visit] at h
    by_cases a : 0 < singleGrid x (pick x b w)
    · obtain ⟨i,j,k,e,_⟩ := (grid_positive _ _).mp a
      exact ⟨i,j,k,e⟩
    · exact ih (advance x b B w) (by omega)

theorem complete (big : 8 ≤ B) (fit : B^2 * 2^b * (n*(s+1)) ≤ p^b)
    {i j k : Fin n} (req : request x i j k) (w : Fin n → ℕ)
    (h : potential B t w i j k) : 0 < visit x b B t w := by
  induction t generalizing w with
  | zero => exact (done h).elim
  | succ t ih =>
    rw [visit]
    by_cases u : covers x (pick x b w) i j k
    · exact add_pos_of_pos_of_nonneg ((grid_positive _ _).mpr ⟨i,j,k,req,u⟩) (nonneg ..)
    · exact add_pos_of_nonneg_of_pos (grid_nonneg ..) (ih _ (drop x big fit h u))

def answer (b B t : ℕ) := visit x b B (t*3) (fun _ => 1)

theorem verdict (big : 8 ≤ B) (fit : B^2 * 2^b * (n*(s+1)) ≤ p^b) (start : n < B^t) :
    answer x b B t ≠ 0 ↔ yes x := by
  constructor
  · intro h
    exact sound x b B (t*3) (fun _ => 1) (lt_of_le_of_ne (nonneg ..) (Ne.symm h))
  · rintro ⟨i,j,k,h⟩
    exact ne_of_gt (complete x big fit h _ (fresh start i j k))

end Walk
end Cover
end Close.Outer
