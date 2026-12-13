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

theorem Erdos910.Rudin.Plane.lemma2 {S K : Set E} {V : Section Q} (hKV : K ⊆ V.carrier)
    (hstrip : ∀ X : Section Q, X.IsStrip V →
      ∃ Y : Section Q, Y.IsStrip X ∧ Y.carrier ∩ K ∩ S = ∅) :
    Q.ShrinksAway S K := by sorry
