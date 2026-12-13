import Mathlib
import Definitions.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.line_of_run {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X) (hXI : X ⊆ Q.I)
    {t : ℕ} {c e : ℝ} (hrun : ∀ x ∈ Icc c e, ∀ x' ∈ Icc c e, InRun (stage t).L (stage t).m x x')
    (hsub : ∀ p ∈ pre X t, p.1 ∈ Icc c e) :
    ∃ c e y, (∀ x ∈ Icc c e, (x, y) ∈ Islice (base planeHomeomorph) (t + 1)) ∧
      ∀ p ∈ pre X t, p.1 ∈ Icc c e ∧ p.2 = y := by sorry
