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

theorem Erdos910.Rudin.Plane.stepB (h2 : ∀ W : Section Q, (W.carrier ∩ B).Nonempty → ∃ (X : Section Q) (S : Set E),
      X.IsStrip W ∧ IsSeparator Q.I S ∧ Disjoint S A ∧ X ∈ Q.G S ∧
      ∀ U ∈ Q.G S, (U.carrier ∩ B).Nonempty)
    {st : St} (hI : Inv A B U r Ω st) (m k : ℕ) :
    ∃ st', Inv A B U r Ω st' ∧ Rel st st' ∧ BTask U Ω m k st' := by sorry
