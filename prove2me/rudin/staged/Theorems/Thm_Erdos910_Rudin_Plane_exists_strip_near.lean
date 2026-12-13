import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_strip_near {U Z : Section Q} (hZ : Z.IsStrip U) {x t : ℝ}
    (hx : x ∈ Ioo (U.i : ℝ) (U.j + 1)) (ht : t ∈ heights U)
    (hp : (stage U.k).φ (x, t) ∈ Z.carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z₀ : Section Q, Z₀.IsStrip Z ∧ ∀ q ∈ Z₀.carrier, ∃ x'' ∈ Ioo (U.i : ℝ) (U.j + 1),
      ∃ t'' ∈ heights U, |t'' - t| < ε ∧ q = (stage U.k).φ (x'', t'') := by sorry
