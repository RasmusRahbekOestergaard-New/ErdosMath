import Submission.Close.Count.Product

/-! The nonzero truncated polynomial forces a minimum sum of credits.
Exponential weighting then bounds an arbitrary nonnegative cost on
active words by the power of a single finite sum. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Count
open Close.Color Close.Join Close.Join.Sheet Close.Choose Close.Score
open Finset BOne.Mixed

variable {H E U W D : Type} {F V : D → Type} {l J d : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype H] [Fintype E] [Fintype U] [Fintype W]
    [Fintype D] [∀ t, Fintype (F t)] [∀ t, Fintype (V t)]
    (S : Sheet l J H E U D F V)

def credits (t : D) := ∑ j, Face.Kernel.credit J (S.level t j).val
def mass (w : D → ℕ) (y : ℕ) := ∑ t, w t * y^(credits S t)

theorem threshold {T : ℕ} {t : Ax d D} (h : t ∈ batches S T d) :
    T ≤ ∑ i, credits S (t i) := by
  obtain ⟨_,hk,ne⟩ := mem_filter.mp h
  have a : ∃ i : Balance.Cells d l, (pattern S t i.1 i.2).val ≠ 0 := by
    by_contra e
    apply ne
    intro i j
    by_contra hn
    exact e ⟨(i,j),hn⟩
  have b := Face.Kernel.active_support a hk
  rw [Fintype.sum_prod_type] at b
  exact b

theorem tilted (w : D → ℕ) {y : ℕ} (hy : 0 < y) (T d : ℕ) :
    volume S w T d * y^T ≤ (mass S w y)^d := by
  let cost := fun t : D => w t*y^credits S t
  have e : (mass S w y)^d = ∑ t : Ax d D, ∏ i, cost (t i) := by
    have e := Fintype.prod_sum (κ := fun _ : Fin d => D) (fun _ : Fin d => cost)
    simpa only [mass,cost,Ax,prod_const,card_univ,Fintype.card_fin] using e
  rw [volume,sum_mul,e]
  apply le_trans _ (sum_le_sum_of_subset (subset_univ (batches S T d)))
  refine sum_le_sum fun t h => ?_
  unfold cost
  rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (threshold S h))

theorem charge (w : D → ℕ) {y g B m v : ℕ} (hy : 0 < y)
    (h : mass S w y * m ≤ B * v * y^g) (d : ℕ) :
    volume S w (g*d) d * m^d ≤ B^d * v^d := by
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < y^(g*d) from Nat.pow_pos hy)
  calc
    _ = volume S w (g*d) d * y^(g*d) * m^d := by ring
    _ ≤ mass S w y ^ d * m^d := Nat.mul_le_mul_right _ (tilted S w hy _ _)
    _ = (mass S w y * m)^d := (mul_pow _ _ _).symm
    _ ≤ (B*v*y^g)^d := Nat.pow_le_pow_left h _
    _ = _ := by rw [mul_pow,mul_pow,← pow_mul]

def missingCount (F : D → Type) [∀ i, Fintype (F i)] (t : D) := Fintype.card (F t)

theorem starts_eq (T d : ℕ) (W : Type) [Fintype W] :
    starts S W T d = Fintype.card D^d +
      (volume S (missingCount F) T d * Fintype.card (H × E)^d *
        (depth H E U W F d + 1) + volume S (missingCount V) T d) := by
  unfold starts leftCount volume
  rw [sum_add_distrib,← sum_mul,← sum_mul]
  simp only [Ax,Fintype.card_fun,Fintype.card_fin,missingCount,width]

end Close.Count
