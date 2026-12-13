import Mathlib
import Definitions.Def_Rudin_Continuum_Lemma3

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
set_option linter.unusedSectionVars false
variable {A B : Set E} {U : Section Q} {r : ℝ} {Ω : ℕ → ℝ × ℝ} {f : ℕ → St}
variable (hr : 0 < r) (hI : ∀ n, Inv A B U r Ω (f n)) (hR : ∀ n, Rel (f n) (f (n + 1)))
include hr hI hR

theorem Erdos910.Rudin.Plane.mem_TT {z : E} (hz : z ∈ TT U r f) :
    ∃ x y, z = (stage U.k).φ (x, y) ∧ (U.i : ℝ) + r ≤ x ∧ x ≤ U.j + 1 - r ∧
      y ∈ heights U ∧ ∀ n, ∀ Z ∈ (f n).L, y ∈ Z.C → Z.a ≤ x ∧ x ≤ Z.b := by sorry
