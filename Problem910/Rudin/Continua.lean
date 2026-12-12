import Rudin.Separators
import Rudin.Bumping

/-!
# Continua, composants and indecomposability

Basic continuum theory needed for Rudin's construction:

* `IsContinuum`, `composant`, `IsIndecomposable`;
* composants are preconnected and, in a nondegenerate continuum, dense;
* in an indecomposable continuum, distinct composants are disjoint;
* every separator of a nondegenerate continuum meets every composant;
* if a set `M ⊆ K` meets every composant in a countable set, then every nontrivial connected
  subset of `M` is dense in `K`.
-/

open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type*} [MetricSpace E]

/-- A continuum: a compact connected set. -/
def IsContinuum (C : Set E) : Prop := IsCompact C ∧ IsConnected C

/-- The composant of `p` in `K`: the union of all proper subcontinua of `K` containing `p`. -/
def composant (K : Set E) (p : E) : Set E :=
  ⋃₀ {C | IsContinuum C ∧ p ∈ C ∧ C ⊆ K ∧ C ≠ K}

/-- `K` is an indecomposable continuum: it is not the union of two proper subcontinua. -/
def IsIndecomposable (K : Set E) : Prop :=
  IsContinuum K ∧ ∀ A B, IsContinuum A → IsContinuum B → A ∪ B = K → A = K ∨ B = K

variable {K : Set E} {p q : E}

theorem composant_subset : composant K p ⊆ K := by
  rintro x ⟨C, ⟨-, -, hCK, -⟩, hx⟩
  exact hCK hx

theorem subset_composant {C : Set E} (hC : IsContinuum C) (hpC : p ∈ C) (hCK : C ⊆ K)
    (hne : C ≠ K) : C ⊆ composant K p :=
  fun _ hx => ⟨C, ⟨hC, hpC, hCK, hne⟩, hx⟩

theorem mem_composant_self (hK : K.Nontrivial) (hp : p ∈ K) : p ∈ composant K p := by
  refine subset_composant ⟨isCompact_singleton, isConnected_singleton⟩ rfl
    (singleton_subset_iff.2 hp) ?_ rfl
  rintro rfl
  exact hK.not_subsingleton subsingleton_singleton

theorem isPreconnected_composant : IsPreconnected (composant K p) :=
  isPreconnected_sUnion p _ (fun _ hC => hC.2.1) (fun _ hC => hC.1.2.isPreconnected)

/-- Composants of a nondegenerate continuum are dense. -/
theorem subset_closure_composant (hK : IsContinuum K) (hnt : K.Nontrivial) (hp : p ∈ K) :
    K ⊆ closure (composant K p) := by
  intro q hq
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hpq : dist q p < ε
  · exact ⟨p, mem_composant_self hnt hp, hpq⟩
  push Not at hpq
  -- bump from `p` towards the sphere of radius `ε/2` around `q`
  set f : E → ℝ := fun y => -dist y q
  have hf : Continuous f := (continuous_id.dist continuous_const).neg
  set S := K ∩ {y | f y ≤ -(ε / 2)} with hS
  have hSc : IsClosed S := hK.1.isClosed.inter (isClosed_le hf continuous_const)
  have hpS : p ∈ S := ⟨hp, show -dist p q ≤ -(ε / 2) by rw [dist_comm]; linarith⟩
  obtain ⟨y, hyC, hyr⟩ := exists_mem_connectedComponentIn_eq_of_continuous hK.2.isPreconnected
    hf hp hpS.2 (hK.1.inter_right (isClosed_le hf continuous_const))
    ⟨q, hq, by simp [f]; linarith⟩
  set C := connectedComponentIn S p
  have hCS : closure C ⊆ S := closure_minimal (connectedComponentIn_subset _ _) hSc
  have hcont : IsContinuum (closure C) :=
    ⟨hK.1.of_isClosed_subset isClosed_closure (hCS.trans inter_subset_left),
      (isConnected_connectedComponentIn_iff.2 hpS).closure⟩
  have hne : closure C ≠ K := by
    intro h
    have hqS := hCS (h ▸ hq)
    have : f q ≤ -(ε / 2) := hqS.2
    simp only [f, dist_self, neg_zero] at this
    linarith
  have hy : y ∈ composant K p :=
    subset_composant hcont (subset_closure (mem_connectedComponentIn hpS))
      (hCS.trans inter_subset_left) hne (subset_closure hyC)
  refine ⟨y, hy, ?_⟩
  simp only [f, neg_inj] at hyr
  rw [dist_comm, hyr]
  linarith

/-- In an indecomposable continuum, the union of two proper subcontinua that meet is a
proper subcontinuum. -/
theorem IsIndecomposable.union_ne {A B : Set E} (hK : IsIndecomposable K) (hA : IsContinuum A)
    (hB : IsContinuum B) (hAK : A ≠ K) (hBK : B ≠ K) (hAB : (A ∩ B).Nonempty) :
    IsContinuum (A ∪ B) ∧ A ∪ B ≠ K := by
  have hU : IsContinuum (A ∪ B) :=
    ⟨hA.1.union hB.1, ⟨hA.2.nonempty.mono subset_union_left,
      hA.2.isPreconnected.union' hAB hB.2.isPreconnected⟩⟩
  refine ⟨hU, fun h => ?_⟩
  rcases hK.2 A B hA hB h with h' | h'
  exacts [hAK h', hBK h']

theorem IsIndecomposable.composant_subset_of_inter (hK : IsIndecomposable K)
    (h : (composant K p ∩ composant K q).Nonempty) : composant K p ⊆ composant K q := by
  obtain ⟨x, ⟨A, ⟨hA, hpA, hAK, hAne⟩, hxA⟩, ⟨B, ⟨hB, hqB, hBK, hBne⟩, hxB⟩⟩ := h
  rintro y ⟨C, ⟨hC, hpC, hCK, hCne⟩, hyC⟩
  obtain ⟨hCA, hCAne⟩ := hK.union_ne hC hA hCne hAne ⟨p, hpC, hpA⟩
  obtain ⟨hCAB, hCABne⟩ := hK.union_ne hCA hB hCAne hBne ⟨x, Or.inr hxA, hxB⟩
  exact subset_composant hCAB (Or.inr hqB) (union_subset (union_subset hCK hAK) hBK) hCABne
    (Or.inl (Or.inl hyC))

/-- In an indecomposable continuum, two composants are equal or disjoint. -/
theorem IsIndecomposable.composant_eq_of_inter (hK : IsIndecomposable K)
    (h : (composant K p ∩ composant K q).Nonempty) : composant K p = composant K q :=
  (hK.composant_subset_of_inter h).antisymm
    (hK.composant_subset_of_inter (by rwa [inter_comm]))

/-- Every separator of a nondegenerate continuum meets every composant. -/
theorem composant_inter_separator_nonempty (hK : IsContinuum K) (hnt : K.Nontrivial)
    (hp : p ∈ K) {F : Set E} (hF : IsSeparator K F) : (composant K p ∩ F).Nonempty :=
  inter_separator_nonempty_of_isPreconnected isPreconnected_composant composant_subset
    (subset_closure_composant hK hnt hp) hF

/-- If `M ⊆ K` meets each composant of `K` in a countable set, then every nontrivial
preconnected subset of `M` is dense in `K`. -/
theorem closure_eq_of_countable_inter_composant (hK : IsContinuum K) {M N : Set E}
    (hMK : M ⊆ K) (hcount : ∀ p, (M ∩ composant K p).Countable) (hNM : N ⊆ M)
    (hN : IsPreconnected N) (hNt : N.Nontrivial) : closure N = K := by
  have hsub : closure N ⊆ K := closure_minimal (hNM.trans hMK) hK.1.isClosed
  by_contra hne
  obtain ⟨x, hx⟩ := hNt.nonempty
  have hcont : IsContinuum (closure N) :=
    ⟨hK.1.of_isClosed_subset isClosed_closure hsub, ⟨⟨x, subset_closure hx⟩, hN.closure⟩⟩
  have hNc : N ⊆ M ∩ composant K x := fun y hy =>
    ⟨hNM hy, subset_composant hcont (subset_closure hx) hsub hne (subset_closure hy)⟩
  exact hNt.not_subsingleton ((hcount x).isTotallyDisconnected N hNc hN)

end Erdos910.Rudin
