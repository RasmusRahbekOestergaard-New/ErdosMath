import Mathlib
import Definitions.Def_Rudin_Continuum_L3Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_root_box {S : Set E} (hSc : IsClosed S) {U : Section Q} (hU : U ∈ Q.G S) :
    ∃ r > 0, (U.i : ℝ) + r < U.j + 1 - r ∧ GB U S ⟨U.i + r, U.j + 1 - r, heights U⟩ := by sorry
