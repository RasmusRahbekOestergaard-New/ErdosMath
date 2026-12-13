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

theorem Erdos910.Rudin.Plane.stepA (hcomp : ∀ p, ¬ ((composant Q.I p ∩ A).Nonempty ∧ (composant Q.I p ∩ B).Nonempty))
    {st : St} (hI : Inv A B U r Ω st) (p : E) :
    ∃ st', Inv A B U r Ω st' ∧ Rel st st' ∧ ATask A U p st' := by sorry
