import Mathlib
import Definitions.Def_Rudin_Continuum_Case2Tools

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.case2ii_proof {A B : Set E} (hB : B ⊆ Q.I) (W : Section Q)
    (hW : ∀ (X : Section Q) (S : Set E), X.IsStrip W → IsSeparator Q.I S → Disjoint S A →
      X ∈ Q.G S → ∃ U ∈ Q.G S, Disjoint U.carrier B)
    {S : Set E} (hS : IsSeparator Q.I S) (hS4 : Q.Lemma4Prop S) (hSA : Disjoint S A) :
    Q.ShrinksAway S (W.carrier ∩ closure B) := by sorry
