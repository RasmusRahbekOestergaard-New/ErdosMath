import Mathlib
import Definitions.Def_Rudin_Continuum_Chart

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_lane_link (n ℓ : ℕ) (hℓ : ℓ < (stage n).L) :
    ∃ A, (stage (n + 1)).m + 1 ≤ A ∧ A < (stage (n + 1)).L ∧
      (Q.Γ (n + 1)).link A ⊆ (Q.Γ n).link ℓ ∧
      numU (base planeHomeomorph) (n + 1) + 2 * numK (base planeHomeomorph) (n + 1) ≤
        A + ℓ * numN (base planeHomeomorph) (n + 1) + 1 ∧
      A + ℓ * numN (base planeHomeomorph) (n + 1) ≤
        numU (base planeHomeomorph) (n + 1) + 2 * numK (base planeHomeomorph) (n + 1) := by sorry
