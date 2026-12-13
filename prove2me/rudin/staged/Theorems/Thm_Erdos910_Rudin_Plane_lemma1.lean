import Mathlib
import Definitions.Def_Rudin_Continuum_Strips
import Definitions.Def_Rudin_Continuum_Subcontinua

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
open Erdos910.Rudin.RudinSeq.Section(IsStrip)

theorem Erdos910.Rudin.Plane.lemma1 {S : Set E} (hS : IsSeparator Q.I S) {𝒦 : Set (Set E)} (h𝒦 : 𝒦.Countable)
    (hK : ∀ K ∈ 𝒦, (∃ p ∈ Q.I, K = composant Q.I p) ∨ Q.ShrinksAway S K) :
    ∃ x ∈ S, ∀ K ∈ 𝒦, x ∉ K := by sorry
