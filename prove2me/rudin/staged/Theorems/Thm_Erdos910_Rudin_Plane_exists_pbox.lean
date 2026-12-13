import Mathlib
import Definitions.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q}

theorem Erdos910.Rudin.Plane.exists_pbox {A B : Set E}
    (h2 : ∀ W : Section Q, (W.carrier ∩ B).Nonempty → ∃ (X : Section Q) (S : Set E),
      X.IsStrip W ∧ IsSeparator Q.I S ∧ Disjoint S A ∧ X ∈ Q.G S ∧
      ∀ U ∈ Q.G S, (U.carrier ∩ B).Nonempty)
    {x₀ y₀ : ℝ} (hx₀ : x₀ ∈ Ioo (U.i : ℝ) (U.j + 1)) (hy₀ : y₀ ∈ heights U)
    (hp : (stage U.k).φ (x₀, y₀) ∈ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Z : Box, Z.Ok U ∧ Lam A B U Z ∧ IsClosed Z.C ∧ Z.C.Nonempty ∧
      Z.C ⊆ Ioo (y₀ - δ) (y₀ + δ) ∧ Z.a ∈ Ioo (x₀ - δ) x₀ ∧ Z.b ∈ Ioo x₀ (x₀ + δ) := by sorry
