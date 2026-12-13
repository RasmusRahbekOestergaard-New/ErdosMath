import Mathlib
import Definitions.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
variable {Z : Type*} [TopologicalSpace Z]

theorem Erdos910.Rudin.split_preimage [T2Space Z] {K : Set (ℝ × ℝ)} {φ : ℝ × ℝ → Z} (hK : IsCompact K)
    (hφ : ContinuousOn φ K) (hinj : InjOn φ K) {X : Set Z} (hXp : IsPreconnected X)
    (hXc : IsClosed X) (hXK : X ⊆ φ '' K) {A B : Set (ℝ × ℝ)} (hA : IsClosed A)
    (hB : IsClosed B) (hcov : ∀ p ∈ K, φ p ∈ X → p ∈ A ∨ p ∈ B)
    (hdis : ∀ p ∈ K, φ p ∈ X → p ∈ A → p ∉ B) :
    (∀ p ∈ K, φ p ∈ X → p ∈ A) ∨ (∀ p ∈ K, φ p ∈ X → p ∈ B) := by sorry
