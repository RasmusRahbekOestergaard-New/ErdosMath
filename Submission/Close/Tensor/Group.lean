import Submission.Close.Tensor.Rebuild
import Submission.Close.Tensor.Segments
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Nat.Find
import Mathlib.Order.Monotone.Basic

noncomputable section
open scoped Classical
namespace Close.Color
open Finset

/-- A nested chain built by adjoining the generators of each step.
The ambient group need not be represented by a basis. -/
def chain {G : Type} [AddCommGroup G] (gen : ℕ → AddSubgroup G) : ℕ → AddSubgroup G
  | 0 => ⊥
  | j+1 => chain gen j ⊔ gen j

variable {G : Type} [AddCommGroup G] (gen : ℕ → AddSubgroup G) {J : ℕ}

theorem increasing : Monotone (chain gen) := by
  apply monotone_nat_of_le_succ
  intro i
  change chain gen i ≤ chain gen i ⊔ gen i
  exact le_sup_left

theorem has_level (J : ℕ) (x : G) : ∃ i, i = J ∨ x ∈ chain gen i :=
  ⟨J, Or.inl rfl⟩

def level (J : ℕ) (x : G) : ℕ := Nat.find (has_level gen J x)

theorem level_le (J : ℕ) (x : G) : level gen J x ≤ J :=
  Nat.find_min' (has_level gen J x) (Or.inl rfl)

@[simp] theorem level_zero (J : ℕ) : level gen J 0 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.find_min' (has_level gen J 0) (Or.inr (chain gen 0).zero_mem))

theorem level_test (x : G) (i : Fin J) :
    level gen J x ≤ i.val ↔ x ∈ chain gen i.val := by
  constructor
  · intro h
    have e : level gen J x = J ∨ x ∈ chain gen (level gen J x) :=
      Nat.find_spec (has_level gen J x)
    exact increasing gen h (e.resolve_left (by omega))
  · exact fun h => Nat.find_min' (has_level gen J x) (Or.inr h)

variable [Fintype G]

def coset (i : ℕ) (x : G) : Finset G := univ.filter fun y => y-x ∈ chain gen i

theorem same_coset (i : ℕ) (x y : G) :
    coset gen i x = coset gen i y ↔ y-x ∈ chain gen i := by
  constructor
  · intro e
    have hy : y ∈ coset gen i y := by simp [coset]
    rw [← e] at hy
    exact (mem_filter.mp hy).2
  · intro h
    ext z
    simp only [coset, mem_filter, mem_univ, true_and]
    constructor
    · intro hz
      rw [show z-y = (z-x)-(y-x) by abel]
      exact (chain gen i).sub_mem hz h
    · intro hz
      rw [show z-x = (z-y)+(y-x) by abel]
      exact (chain gen i).add_mem hz h

theorem coset_test (i : Fin J) (x y : G) :
    coset gen i.val x = coset gen i.val y ↔ level gen J (y-x) ≤ i.val :=
  (same_coset gen _ _ _).trans (level_test gen _ _).symm

/-- General finite grouping. The physical output alphabet is the image,
not a Cartesian product of all possible coset descriptions. -/
structure Groups (P A E U V M D : Type) where
  key : V → Key (P × A) E U
  view : M → V → D

namespace Groups
variable {P A E U V M D : Type}
    [AddCommGroup P] [AddCommGroup A]
    [Fintype V] [Fintype M] (S : Groups P A E U V M D)

def tag (m : M) (v : V) : M × P × D := (m, head (S.key v), S.view m v)

def alphabet : Finset (M × P × D) :=
  (univ : Finset (M × V)).image fun t => S.tag t.1 t.2

abbrev Col := ↥S.alphabet

def col (m : M) (v : V) : S.Col :=
  ⟨S.tag m v, mem_image.mpr ⟨(m,v), mem_univ _, rfl⟩⟩

def header (c : S.Col) := c.val.2.1

abbrev Segment (B : ℕ) := Segments.Part S.header B
abbrev Output (B : ℕ) := S.Segment B × Fin B

variable {B : ℕ} (pos : 0 < B)

def code (pos : 0 < B) (m : M) (v : V) : S.Output B :=
  Segments.locate S.header pos (S.col m v)

theorem code_eq (m n : M) (x y : V) :
    S.code pos m x = S.code pos n y ↔
      m = n ∧ head (S.key x) = head (S.key y) ∧ S.view m x = S.view n y := by
  rw [code, code, (Segments.injective S.header pos).eq_iff, Subtype.ext_iff]
  simp [col, tag]

def pay (pos : 0 < B) (c : S.Output B) (v : V) : ℤ :=
  if ∃ m, S.code pos m v = c then 1 else 0

theorem pay_eq (m : M) (x y : V) :
    S.pay pos (S.code pos m x) y =
      if head (S.key x) = head (S.key y) ∧ S.view m x = S.view m y then 1 else 0 := by
  have e : (∃ n, S.code pos n y = S.code pos m x) ↔
      head (S.key x) = head (S.key y) ∧ S.view m x = S.view m y := by
    constructor
    · rintro ⟨n, h⟩
      obtain ⟨rfl, a, b⟩ := (S.code_eq pos m n x y).mp h.symm
      exact ⟨a,b⟩
    · rintro ⟨a,b⟩
      exact ⟨m, ((S.code_eq pos m m x y).mpr ⟨rfl,a,b⟩).symm⟩
  simp only [pay, e]

theorem gate : gated S.key (fun i : S.Segment B => i.1) (S.pay pos) = S.pay pos := by
  apply supported
  intro c v h
  by_cases q : ∃ m, S.code pos m v = c
  · obtain ⟨m, rfl⟩ := q
    rfl
  · simp [pay, q] at h

theorem count [Fintype P] :
    Fintype.card (S.Segment B) * B ≤ S.alphabet.card + Fintype.card P * B := by
  simpa [Col] using Segments.parts S.header B

end Groups
end Close.Color
