import Mathlib
import Definitions.Def_E5_Defs

open Filter MeasureTheory Real Set
open scoped Topology
open Erdos5
theorem solution : IsClosed limitPointSet := isClosed_setOfPred_clusterPt
