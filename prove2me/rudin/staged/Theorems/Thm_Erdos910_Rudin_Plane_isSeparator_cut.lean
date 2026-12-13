import Mathlib
import Definitions.Def_Rudin_Continuum_Separation

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains

theorem Erdos910.Rudin.Plane.isSeparator_cut {x₀ : ℝ} (h1 : 1 < x₀) (h2 : x₀ + 1 < (stage 0).L) :
    IsSeparator Q.I (Q.I ∩ (stage 0).cut x₀) := by sorry
