import Submission.Close.Tensor.Balance
import Mathlib.Data.Fintype.Pi

namespace Close.Balance
open Face.Kernel Finset

variable {d l J T : ℕ}

theorem invariant (f : Cells d l → Fin J) (e : Equiv.Perm (Cells d l)) :
    ∑ i, load (f ∘ e) i = deficit f := by
  have eq := Equiv.sum_comp e (fun t => cost (f t))
  rw [Fintype.sum_prod_type] at eq
  exact eq

theorem load_bound (f : Cells d l → Fin J) (i : Fin d) :
    d * load (f ∘ perm f) i ≤ deficit f + d * J := by
  have h := good f
  calc
    d * load (f ∘ perm f) i = ∑ _ : Fin d, load (f ∘ perm f) i := by simp
    _ ≤ ∑ j, (load (f ∘ perm f) j + J) := sum_le_sum fun j _ => h i j
    _ = _ := by rw [sum_add_distrib, invariant]; simp

/-- One common finite alphabet for every nonzero coefficient. -/
def cap (T d l J : ℕ) := T/d + l + J
def modes (l J c : ℕ) : Finset (Fin l → Fin J) :=
  univ.filter (fun s => deficit s ≤ c)
abbrev Mode (l J c : ℕ) := ↥(modes l J c)

theorem admissible (f : Cells d l → Fin J) (nz : B T f ≠ 0) (i : Fin d) :
    (fun k => f (perm f (i,k))) ∈ modes l J (cap T d l J) := by
  have total := layers_high f nz
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at total
  have loadle := load_bound f i
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have cut : T < d*(T/d+1) := by
    have eq := Nat.mod_add_div T d
    have rest := Nat.mod_lt T hd
    rw [Nat.mul_succ]
    omega
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  change load (f ∘ perm f) i ≤ T/d + l + J
  by_contra h
  have over := Nat.mul_le_mul_left d
    (show T/d+l+J+1 ≤ load (f ∘ perm f) i by omega)
  simp only [Nat.mul_add, Nat.mul_one] at over cut
  omega

noncomputable def axis (f : Cells d l → Fin J) (nz : B T f ≠ 0) (i : Fin d) :
    Mode l J (cap T d l J) :=
  ⟨fun k => f (perm f (i,k)), admissible f nz i⟩

theorem cap_at_multiple (d J b : ℕ) (hd : 0 < d) :
    cap (b*J*d) d J J = (b+2)*J := by
  unfold cap
  rw [Nat.mul_div_cancel _ hd]
  ring

end Close.Balance
