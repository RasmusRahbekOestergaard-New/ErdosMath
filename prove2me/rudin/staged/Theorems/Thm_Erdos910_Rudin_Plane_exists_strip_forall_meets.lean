import Mathlib
import Definitions.Def_Rudin_Continuum_Strips

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)

theorem Erdos910.Rudin.Plane.exists_strip_forall_meets (V W : Section Q) (h : (V.carrier ∩ W.carrier).Nonempty) :
    ∃ X : Section Q, X.IsStrip V ∧
      ∀ X' : Section Q, X'.IsStrip X → (X'.carrier ∩ W.carrier).Nonempty := by sorry
