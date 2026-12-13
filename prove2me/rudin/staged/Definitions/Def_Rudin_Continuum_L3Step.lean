import Mathlib
import Definitions.Def_Rudin_Continuum_L3Tools

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

/-- A state of the construction: leaves and chosen points. -/
structure St where
  L : Set Box
  pt : ℕ → Option (ℝ × ℝ)

/-- The heights of the chosen points. -/
def St.heights (st : St) : Set ℝ := {y | ∃ m x, st.pt m = some (x, y)}

section steps

variable (A B : Set E) (U : Section Q) (r : ℝ) (Ω : ℕ → ℝ × ℝ)

/-- The `m`-th interval of heights. -/
def Om (m : ℕ) : Set ℝ := Ioo (Ω m).1 (Ω m).2

/-- The invariant of the construction. -/
structure Inv (st : St) : Prop where
  ok : ∀ β ∈ st.L, β.Ok U
  lam : ∀ β ∈ st.L, Lam A B U β
  lo : ∀ β ∈ st.L, (U.i : ℝ) + r ≤ β.a
  hi : ∀ β ∈ st.L, β.b ≤ U.j + 1 - r
  disj : ∀ β ∈ st.L, ∀ β' ∈ st.L, β ≠ β' → Disjoint β.C β'.C
  cover : ∀ y ∈ heights U, ∃ β ∈ st.L, y ∈ β.C
  fin : st.heights.Finite
  ptB : ∀ m x y, st.pt m = some (x, y) →
    (stage U.k).φ (x, y) ∈ B ∧ y ∈ heights U ∧ y ∈ Om Ω m
  ptin : ∀ m x y, st.pt m = some (x, y) → ∀ β ∈ st.L, y ∈ β.C → x ∈ Ioo β.a β.b
  uniq : ∀ m m' x x' y, st.pt m = some (x, y) → st.pt m' = some (x', y) → x = x'

/-- One state refines another. -/
def Rel (st st' : St) : Prop :=
  (∀ Z ∈ st'.L, ∃ β ∈ st.L, β.a ≤ Z.a ∧ Z.b ≤ β.b ∧ Z.C ⊆ β.C) ∧
    ∀ m q, st.pt m = some q → st'.pt m = some q

/-- The record of an A-step for `p`. -/
def ATask (p : E) (st : St) : Prop :=
  p ∈ A → ∀ x y, p = (stage U.k).φ (x, y) → x ∈ Ioo (U.i : ℝ) (U.j + 1) → y ∈ heights U →
    ∀ Z ∈ st.L, y ∈ Z.C → x ∉ Icc Z.a Z.b

/-- The record of a B-step for `(m, k)`. -/
def BTask (m k : ℕ) (st : St) : Prop :=
  heights U ∩ Om Ω m = ∅ ∨ ∃ x y, st.pt m = some (x, y) ∧ ∃ Z ∈ st.L, Z.C.Nonempty ∧
    Z.C ⊆ Om Ω m ∧ ∀ x' ∈ Icc Z.a Z.b, ∀ y' ∈ Z.C,
      dist ((stage U.k).φ (x', y')) ((stage U.k).φ (x, y)) < 1 / ((k : ℝ) + 1)

variable {A B U r Ω}

end steps

end Plane

end

end Erdos910.Rudin
