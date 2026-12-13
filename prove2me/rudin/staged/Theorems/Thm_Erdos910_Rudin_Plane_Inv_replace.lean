import Mathlib
import Definitions.Def_Rudin_Continuum_L3Step

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable (A B : Set E) (U : Section Q) (r : ℝ) (Ω : ℕ → ℝ × ℝ)
variable {A B U r Ω}

theorem Erdos910.Rudin.Plane.Inv.replace {st : St} (hI : Inv A B U r Ω st) {β β₁ β₂ : Box} (hβ : β ∈ st.L)
    (hC : β₁.C ∪ β₂.C = β.C) (hd : Disjoint β₁.C β₂.C) (hok₁ : β₁.Ok U) (hok₂ : β₂.Ok U)
    (hl₁ : Lam A B U β₁) (hl₂ : Lam A B U β₂)
    (ha₁ : β.a ≤ β₁.a) (hb₁ : β₁.b ≤ β.b) (ha₂ : β.a ≤ β₂.a) (hb₂ : β₂.b ≤ β.b)
    (hp₁ : ∀ m x y, st.pt m = some (x, y) → y ∈ β₁.C → x ∈ Ioo β₁.a β₁.b)
    (hp₂ : ∀ m x y, st.pt m = some (x, y) → y ∈ β₂.C → x ∈ Ioo β₂.a β₂.b) :
    Inv A B U r Ω ⟨(st.L \ {β}) ∪ {β₁, β₂}, st.pt⟩ ∧
      Rel st ⟨(st.L \ {β}) ∪ {β₁, β₂}, st.pt⟩ := by sorry
