import Mathlib

open Filter Cardinal SimpleGraph Set
open scoped Cardinal

universe u

namespace FC

/-- formal-conjectures: the minimum number of edges to delete from `G` to make it bipartite. -/
noncomputable def bipartiteDistance {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
    Set.ncard (G.edgeSet \ H.edgeSet) = k}

/-- formal-conjectures: `h_G(n)`. -/
noncomputable def hG {V : Type*} (G : SimpleGraph V) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Set V, S.ncard = n ∧ bipartiteDistance (G.induce S) = k}

/-- formal-conjectures (`FormalConjecturesForMathlib`): the chromatic cardinal. -/
noncomputable def chromaticCardinal {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}

/-- The statement `erdos_111` of formal-conjectures (vertex types in `Type`). -/
def Erdos111Statement : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), chromaticCardinal G = ℵ_ 1 →
    Filter.Tendsto (fun n : ℕ => (hG G n : ℝ) / n) Filter.atTop Filter.atTop

end FC

namespace Plasma

/-- Plasma: the least number of edges whose deletion leaves the subgraph `H` bipartite. -/
noncomputable def bipartizationNumber {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : ℕ :=
  sInf {k : ℕ | ∃ D ⊆ H.edgeSet, D.ncard = k ∧ (H.deleteEdges D).coe.IsBipartite}

/-- Plasma: `h G n`. -/
noncomputable def h {V : Type*} (G : SimpleGraph V) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ H : G.Subgraph, H.verts.Finite ∧ H.verts.ncard = n ∧
    bipartizationNumber H = k}

/-- Plasma: the chromatic cardinal. -/
noncomputable def chromaticCardinal {V : Type u} (G : SimpleGraph V) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ α : Type u, Cardinal.mk α = κ ∧ Nonempty (G.Coloring α)}

/-- The statement `Erdos111.erdos_111` of Plasma's `Challenge.lean`, for vertex types in
`Type` (Plasma states it for every universe). -/
def Erdos111Statement : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), chromaticCardinal G = ℵ₁ →
    Tendsto (fun n : ℕ => (h G n : ℝ) / n) atTop atTop

end Plasma

namespace Erdos111Bridge

open Plasma FC

variable {V : Type*} {G : SimpleGraph V}

end Erdos111Bridge

namespace Erdos111Bridge

open Plasma FC

end Erdos111Bridge
