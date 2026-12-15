import Mathlib
import Definitions.Def_HL_Counting

open Finset MeasureTheory ProbabilityTheory

namespace HollandLeinhardt

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

open Classical in
/-- `H_u`: the number of `k`-subgraphs whose isomorphism class is `u`. -/
noncomputable def H (u : ι) (ω : Ω) : ℝ := #{K ∈ subsets V k | cls ω K = u}

/-- `P_K(u)`: the probability that the subgraph on `K` is in class `u`. -/
noncomputable def P (K : Finset V) (u : ι) : ℝ := μ.real {ω | cls ω K = u}

/-- `P_{K,L}(u,v)`: the probability that `K` is in class `u` and `L` in class `v`. -/
noncomputable def P2 (K L : Finset V) (u v : ι) : ℝ := μ.real {ω | cls ω K = u ∧ cls ω L = v}

/-- `p̄(u)`: the average over all `k`-subgraphs of the probability of class `u`. -/
noncomputable def pbar (u : ι) : ℝ :=
  (∑ K ∈ subsets V k, P μ cls K u) / (Fintype.card V).choose k

/-- `p̄_j(u,v)` (14.16): the average over all pairs of `k`-subgraphs with `j` common nodes of the
probability that the first is in class `u` and the second in class `v`. -/
noncomputable def pbarj (j : ℕ) (u v : ι) : ℝ :=
  (∑ p ∈ pairsWith V k j, P2 μ cls p.1 p.2 u v) /
    ((Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) * k.choose j)

section Indicators

variable {μ k cls}
variable (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u})
include hcls

end Indicators

end HollandLeinhardt
