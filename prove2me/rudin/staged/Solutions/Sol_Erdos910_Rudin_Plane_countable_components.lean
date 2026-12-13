import Mathlib
import Definitions.Def_Rudin_Construction
import Definitions.Def_Rudin_Continuum_Subcontinua
import Theorems.Thm_Erdos910_Rudin_Plane_not_two_bad
import Theorems.Thm_Erdos910_Rudin_Plane_line_of_no_bad
import Theorems.Thm_Erdos910_Rudin_Plane_line_of_one_bad
import Theorems.Thm_Erdos910_Rudin_Plane_cover_of_line

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution {X : Set E} (hXc : IsClosed X) (hXp : IsPreconnected X)
    (hXI : X ⊆ Q.I) (hne : X ≠ Q.I) (W : Section Q) :
    ∃ T : Set E, T.Countable ∧ T ⊆ W.carrier ∧
      X ∩ W.carrier ⊆ ⋃ z ∈ T, connectedComponentIn W.carrier z := by
  suffices h : ∃ t c e y, (∀ x ∈ Icc c e, (x, y) ∈ Islice (base planeHomeomorph) (t + 1)) ∧
      ∀ p ∈ pre X t, (stage t).φ p ∈ W.carrier → p.1 ∈ Icc c e ∧ p.2 = y by
    obtain ⟨t, c, e, y, h1, h2⟩ := h
    exact cover_of_line hXI W h1 h2
  by_cases hbad : ∀ r : Fin 3, pt (base planeHomeomorph) r ∉ X
  · exact line_of_no_bad hXc hXp hXI W hbad
  · push Not at hbad
    obtain ⟨r, hr⟩ := hbad
    by_cases hr1 : pt (base planeHomeomorph) (r + 1) ∈ X
    · refine (not_two_bad hXc hXp hXI hne hr1 ?_).elim
      rwa [show r + 1 + 2 = r by fin_cases r <;> rfl]
    · exact line_of_one_bad hXc hXp hXI W hr hr1
