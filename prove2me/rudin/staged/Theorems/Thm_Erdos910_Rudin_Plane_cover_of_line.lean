import Mathlib
import Definitions.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.cover_of_line {X : Set E} (hXI : X ⊆ Q.I) (W : Section Q) {t : ℕ} {c e y : ℝ}
    (hline : ∀ x ∈ Icc c e, (x, y) ∈ Islice (base planeHomeomorph) (t + 1))
    (hpt : ∀ p ∈ pre X t, (stage t).φ p ∈ W.carrier → p.1 ∈ Icc c e ∧ p.2 = y) :
    ∃ T : Set E, T.Countable ∧ T ⊆ W.carrier ∧
      X ∩ W.carrier ⊆ ⋃ z ∈ T, connectedComponentIn W.carrier z := by sorry
