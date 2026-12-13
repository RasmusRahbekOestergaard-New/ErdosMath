import HollandLeinhardt.Theorem

/-!
# Random digraphs, isomorphism classes, and the dyad and triad censuses

Here the abstract classification `cls` of `Theorem.lean` is made concrete. A random digraph on
the nodes `Fin g` is a family of Boolean arc indicators `X ω i j` (an arc `i → j`); loops are
ignored. The `k`-subgraph on a node set `K` is relabelled by `Fin k` in increasing order, and
its class is its isomorphism class: two digraphs on `Fin k` are isomorphic when a permutation of
the nodes carries the arcs of one onto the arcs of the other.

Specialising Theorem 14.2 to `k = 2` gives the moments of the dyad census (mutual, asymmetric and
null dyads, W&F p. 579), and to `k = 3` the moments of the triad census (W&F §14.3.2).
-/

open Finset MeasureTheory ProbabilityTheory

namespace HollandLeinhardt

/-- A labelled digraph on `Fin k`, given by its arc indicators (the diagonal is ignored). -/
abbrev Digraph (k : ℕ) := Fin k → Fin k → Bool

/-- Two digraphs on `Fin k` are isomorphic when some permutation of the nodes maps the arcs of
the first onto the arcs of the second. -/
def Isomorphic {k : ℕ} (A B : Digraph k) : Prop :=
  ∃ σ : Equiv.Perm (Fin k), ∀ a b, a ≠ b → A (σ a) (σ b) = B a b

instance isoSetoid (k : ℕ) : Setoid (Digraph k) where
  r := Isomorphic
  iseqv := by
    refine ⟨fun A => ⟨1, fun _ _ _ => rfl⟩, ?_, ?_⟩
    · rintro A B ⟨σ, h⟩
      refine ⟨σ⁻¹, fun a b hab => ?_⟩
      rw [← h _ _ ((σ⁻¹).injective.ne hab)]
      simp
    · rintro A B C ⟨σ, h₁⟩ ⟨τ, h₂⟩
      refine ⟨τ.trans σ, fun a b hab => ?_⟩
      rw [← h₂ a b hab, ← h₁ _ _ (τ.injective.ne hab)]
      rfl

instance (k : ℕ) : DecidableRel (α := Digraph k) (· ≈ ·) := fun A B =>
  inferInstanceAs (Decidable (∃ σ : Equiv.Perm (Fin k), ∀ a b, a ≠ b → A (σ a) (σ b) = B a b))

/-- The isomorphism classes of digraphs on `k` nodes. For `k = 3` these are the 16 triad types
(003, 012, 102, …, 300) of the MAN classification. -/
abbrev IsoClass (k : ℕ) := Quotient (isoSetoid k)

/-- There are exactly three dyad types: mutual, asymmetric and null. -/
theorem card_isoClass_two : Fintype.card (IsoClass 2) = 3 := by decide

/-- There are exactly sixteen triad types (the MAN classification 003, 012, …, 300).
Checked by the kernel, which takes about 20 seconds. -/
theorem card_isoClass_three : Fintype.card (IsoClass 3) = 16 := by decide +kernel

variable {g : ℕ}

/-- The subgraph induced on `K`, relabelled by `Fin k` in increasing order of the nodes
(and the empty digraph when `K` does not have `k` nodes). -/
noncomputable def induced (k : ℕ) (A : Fin g → Fin g → Bool) (K : Finset (Fin g)) :
    Digraph k :=
  if h : #K = k then fun a b => A (K.orderEmbOfFin h a) (K.orderEmbOfFin h b)
  else fun _ _ => false

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The isomorphism class of the `k`-subgraph on `K` of the random digraph `X` at outcome `ω`. -/
noncomputable def subgraphClass (k : ℕ) (X : Ω → Fin g → Fin g → Bool) (ω : Ω)
    (K : Finset (Fin g)) : IsoClass k :=
  ⟦induced k (X ω) K⟧

/-- If every arc indicator is measurable, every event "the subgraph on `K` is of type `u`" is
measurable. -/
theorem measurableSet_subgraphClass {k : ℕ} {X : Ω → Fin g → Fin g → Bool}
    (hX : ∀ i j, Measurable fun ω => X ω i j) (K : Finset (Fin g)) (u : IsoClass k) :
    MeasurableSet {ω | subgraphClass k X ω K = u} := by
  have hm : Measurable fun ω => induced k (X ω) K := by
    unfold induced
    split_ifs with h
    · exact measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => hX _ _
    · exact measurable_const
  exact hm (Set.toFinite {A : Digraph k | (⟦A⟧ : IsoClass k) = u}).measurableSet

/-! ### The dyad census (`k = 2`) -/

/-- The mutual dyad `i ⇄ j`. -/
def dyadMutual : IsoClass 2 := ⟦fun _ _ => true⟧
/-- The asymmetric dyad `i → j`. -/
def dyadAsym : IsoClass 2 := ⟦fun a b => decide (a < b)⟧
/-- The null dyad. -/
def dyadNull : IsoClass 2 := ⟦fun _ _ => false⟧

theorem dyadMutual_ne_dyadAsym : dyadMutual ≠ dyadAsym := by decide
theorem dyadMutual_ne_dyadNull : dyadMutual ≠ dyadNull := by decide
theorem dyadAsym_ne_dyadNull : dyadAsym ≠ dyadNull := by decide

variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX

/-- Mean of a dyad count: `E(H_u) = C(g,2) p̄(u)`; for example `E(M) = C(g,2) p̄(M)`. -/
theorem dyad_mean (u : IsoClass 2) :
    μ[H 2 (subgraphClass 2 X) u] = g.choose 2 * pbar μ 2 (subgraphClass 2 X) u := by
  simpa using integral_H_eq μ 2 (subgraphClass 2 X) (measurableSet_subgraphClass hX) u

/-- Variance of a dyad count, e.g. of the number `M` of dyadMutual dyads:
`Var(H_u) = C(g,2){p̄(u)(1-p̄(u)) + C(g-2,2)[p̄₀(u,u) - p̄(u)²] + 2(g-2)[p̄₁(u,u) - p̄(u)²]}`. -/
theorem dyad_variance (u : IsoClass 2) :
    Var[H 2 (subgraphClass 2 X) u; μ] = g.choose 2 *
      (pbar μ 2 (subgraphClass 2 X) u * (1 - pbar μ 2 (subgraphClass 2 X) u) +
        (g - 2).choose 2 * (pbarj μ 2 (subgraphClass 2 X) 0 u u -
          pbar μ 2 (subgraphClass 2 X) u ^ 2) +
        2 * (g - 2 : ℕ) * (pbarj μ 2 (subgraphClass 2 X) 1 u u -
          pbar μ 2 (subgraphClass 2 X) u ^ 2)) := by
  rw [variance_H μ 2 _ (measurableSet_subgraphClass hX)]
  simp only [Fintype.card_fin, sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, show Nat.choose 2 1 = 2 from rfl]
  push_cast
  ring

/-- Covariance of two different dyad counts, e.g. of the numbers of dyadMutual and dyadAsym
dyads: `Cov(H_u,H_v) = C(g,2){-p̄(u)p̄(v) + C(g-2,2)[p̄₀(u,v) - p̄(u)p̄(v)]
+ 2(g-2)[p̄₁(u,v) - p̄(u)p̄(v)]}`. -/
theorem dyad_covariance {u v : IsoClass 2} (huv : u ≠ v) :
    cov[H 2 (subgraphClass 2 X) u, H 2 (subgraphClass 2 X) v; μ] = g.choose 2 *
      (-(pbar μ 2 (subgraphClass 2 X) u * pbar μ 2 (subgraphClass 2 X) v) +
        (g - 2).choose 2 * (pbarj μ 2 (subgraphClass 2 X) 0 u v -
          pbar μ 2 (subgraphClass 2 X) u * pbar μ 2 (subgraphClass 2 X) v) +
        2 * (g - 2 : ℕ) * (pbarj μ 2 (subgraphClass 2 X) 1 u v -
          pbar μ 2 (subgraphClass 2 X) u * pbar μ 2 (subgraphClass 2 X) v)) := by
  rw [covariance_H μ 2 _ (measurableSet_subgraphClass hX) huv]
  simp only [Fintype.card_fin, sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, show Nat.choose 2 1 = 2 from rfl]
  push_cast
  ring

/-! ### The triad census (`k = 3`, W&F §14.3.2) -/

/-- Mean of a triad count: `E(T_u) = C(g,3) p̄(u)`. -/
theorem triad_mean (u : IsoClass 3) :
    μ[H 3 (subgraphClass 3 X) u] = g.choose 3 * pbar μ 3 (subgraphClass 3 X) u := by
  simpa using integral_H_eq μ 3 (subgraphClass 3 X) (measurableSet_subgraphClass hX) u

/-- Variance of a triad count:
`Var(T_u) = C(g,3){p̄(u)(1-p̄(u)) + ∑_{j=0}^{2} C(g-3,3-j)C(3,j)[p̄_j(u,u) - p̄(u)²]}`,
written out as `C(g-3,3)`, `3 C(g-3,2)` and `3(g-3)` for `j = 0, 1, 2`. -/
theorem triad_variance (u : IsoClass 3) :
    Var[H 3 (subgraphClass 3 X) u; μ] = g.choose 3 *
      (pbar μ 3 (subgraphClass 3 X) u * (1 - pbar μ 3 (subgraphClass 3 X) u) +
        (g - 3).choose 3 * (pbarj μ 3 (subgraphClass 3 X) 0 u u -
          pbar μ 3 (subgraphClass 3 X) u ^ 2) +
        3 * (g - 3).choose 2 * (pbarj μ 3 (subgraphClass 3 X) 1 u u -
          pbar μ 3 (subgraphClass 3 X) u ^ 2) +
        3 * (g - 3 : ℕ) * (pbarj μ 3 (subgraphClass 3 X) 2 u u -
          pbar μ 3 (subgraphClass 3 X) u ^ 2)) := by
  rw [variance_H μ 3 _ (measurableSet_subgraphClass hX)]
  simp only [Fintype.card_fin, sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, show Nat.choose 3 1 = 3 from rfl,
    show Nat.choose 3 2 = 3 from rfl]
  push_cast
  ring

/-- Covariance of the counts of two different triad types:
`Cov(T_u,T_v) = C(g,3){-p̄(u)p̄(v) + ∑_{j=0}^{2} C(g-3,3-j)C(3,j)[p̄_j(u,v) - p̄(u)p̄(v)]}`. -/
theorem triad_covariance {u v : IsoClass 3} (huv : u ≠ v) :
    cov[H 3 (subgraphClass 3 X) u, H 3 (subgraphClass 3 X) v; μ] = g.choose 3 *
      (-(pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v) +
        (g - 3).choose 3 * (pbarj μ 3 (subgraphClass 3 X) 0 u v -
          pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v) +
        3 * (g - 3).choose 2 * (pbarj μ 3 (subgraphClass 3 X) 1 u v -
          pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v) +
        3 * (g - 3 : ℕ) * (pbarj μ 3 (subgraphClass 3 X) 2 u v -
          pbar μ 3 (subgraphClass 3 X) u * pbar μ 3 (subgraphClass 3 X) v)) := by
  rw [covariance_H μ 3 _ (measurableSet_subgraphClass hX) huv]
  simp only [Fintype.card_fin, sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, show Nat.choose 3 1 = 3 from rfl,
    show Nat.choose 3 2 = 3 from rfl]
  push_cast
  ring

end HollandLeinhardt
