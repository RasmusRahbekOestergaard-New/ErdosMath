import Submission.Face.Layers
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-! Stable ordering by the level followed by the original column-major
index. Deal successive entries to the d rows in round-robin order.
Both directions of the permutation can be read by counting comparisons
on a logarithmic number of positions, with no table of permutations. -/
noncomputable section
namespace Close.Balance
open Finset

abbrev Cells (d l : ℕ) := Fin d × Fin l

variable {d l J : ℕ}

def cost (x : Fin J) := J - x.val
def load (f : Cells d l → Fin J) (i : Fin d) := ∑ k, cost (f (i,k))
def Good (f : Cells d l → Fin J) : Prop := ∀ i j, load f i ≤ load f j + J

def column (d l : ℕ) : Cells d l ≃ Fin (l*d) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

theorem column_val (x : Cells d l) : (column d l x).val = x.1.val + d * x.2.val := rfl

def ticket (f : Cells d l → Fin J) (x : Cells d l) :=
  (column d l x).val + l*d*(f x).val

theorem earlier {f : Cells d l → Fin J} {x y : Cells d l} (h : (f x).val < (f y).val) :
    ticket f x < ticket f y := by
  have h1 := (column d l x).isLt
  have h2 := Nat.mul_le_mul_left (l*d) h
  rw [Nat.mul_succ] at h2
  unfold ticket
  omega

theorem unique (f : Cells d l → Fin J) : Function.Injective (ticket f) := by
  intro x y he
  rcases lt_trichotomy (f x).val (f y).val with h | h | h
  · exact False.elim ((earlier h).ne he)
  · unfold ticket at he
    rw [h] at he
    exact (column d l).injective (Fin.ext (Nat.add_right_cancel he))
  · exact False.elim ((earlier h).ne he.symm)

def before (f : Cells d l → Fin J) (x : Cells d l) :=
  univ.filter (fun y => ticket f y < ticket f x)

theorem strict (f : Cells d l → Fin J) {x y : Cells d l} (h : ticket f x < ticket f y) :
    (before f x).card < (before f y).card := by
  apply card_lt_card
  constructor
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hz).2).trans h⟩
  · intro sub
    have inx : x ∈ before f y := mem_filter.mpr ⟨mem_univ _,h⟩
    exact lt_irrefl _ (mem_filter.mp (sub inx)).2

def slot (f : Cells d l → Fin J) (x : Cells d l) : Fin (l*d) :=
  ⟨(before f x).card,by
    have h : before f x ⊂ univ := by
      refine ⟨subset_univ _,fun sub => ?_⟩
      exact lt_irrefl _ (mem_filter.mp (sub (mem_univ x))).2
    simpa [Cells,Nat.mul_comm] using card_lt_card h⟩

theorem slot_injective (f : Cells d l → Fin J) : Function.Injective (slot f) := by
  intro x y eq
  have same : (before f x).card = (before f y).card := congrArg Fin.val eq
  apply unique f
  exact le_antisymm (le_of_not_gt (fun h => (strict f h).ne same.symm))
    (le_of_not_gt (fun h => (strict f h).ne same))

def order (f : Cells d l → Fin J) : Cells d l ≃ Fin (l*d) :=
  Equiv.ofBijective (slot f) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨slot_injective f, by simp [Cells,Nat.mul_comm]⟩)

def perm (f : Cells d l → Fin J) := (column d l).trans (order f).symm

theorem placed (f : Cells d l → Fin J) (x : Cells d l) :
    slot f (perm f x) = column d l x := (order f).apply_symm_apply _

theorem rank_of (f : Cells d l → Fin J) (x : Cells d l) :
    column d l ((perm f).symm x) = slot f x := by
  rw [← placed f, Equiv.apply_symm_apply]

theorem decreasing (f : Cells d l → Fin J) (x y : Cells d l)
    (h : (column d l x).val ≤ (column d l y).val) :
    cost (f (perm f y)) ≤ cost (f (perm f x)) := by
  apply Nat.sub_le_sub_left
  by_contra! bad
  have lt : (slot f (perm f y)).val < (slot f (perm f x)).val := strict f (earlier bad)
  rw [placed,placed] at lt
  omega

theorem good (f : Cells d l → Fin J) : Good (f ∘ perm f) := by
  intro i j
  cases l with
  | zero => simp [load]
  | succ m =>
    let g := fun (a : Fin d) (k : Fin (m+1)) => cost (f (perm f (a,k)))
    have h : (∑ k : Fin m, g i k.succ) ≤ ∑ k : Fin m, g j k.castSucc := by
      refine sum_le_sum fun k _ => decreasing f (j,k.castSucc) (i,k.succ) ?_
      simp only [column_val, Fin.val_castSucc, Fin.val_succ, Nat.mul_succ]
      omega
    have h0 : g i 0 ≤ J := Nat.sub_le _ _
    change (∑ k, g i k) ≤ (∑ k, g j k) + J
    rw [Fin.sum_univ_succ (g i),Fin.sum_univ_castSucc (g j)]
    omega

end Close.Balance
