import Rudin.Continua

/-!
# Proper subcontinua of indecomposable continua are nowhere dense

If `K` is an indecomposable continuum and `A ⊊ K` is a subcontinuum, then `A` has empty
interior relative to `K`.

Proof sketch (Kuratowski). Suppose an open set `U` meets `K` and `U ∩ K ⊆ A`. Put
`B = closure (K \ A)`, so that `K = A ∪ B`, `B ≠ K`, and every point of `B` lies in a
connected subset of `B` whose closure meets `A` (boundary bumping). If `B` is connected,
`K = A ∪ B` is a decomposition. Otherwise split `B = B₁ ⊔ B₂`; then `A ∪ B₁` and `A ∪ B₂`
are proper subcontinua covering `K`.
-/

open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type*} [MetricSpace E] {K A : Set E}

/-- Every point of `closure (K \ A)` lies in a preconnected subset of `closure (K \ A)`
whose closure meets `A`. -/
theorem exists_preconnected_closure_meets (hK : IsContinuum K) (hA : IsContinuum A)
    (hAK : A ⊆ K) {x : E} (hxB : x ∈ closure (K \ A)) :
    ∃ T ⊆ closure (K \ A), x ∈ T ∧ IsPreconnected T ∧ (closure T ∩ A).Nonempty := by
  have hBK : closure (K \ A) ⊆ K := closure_minimal sdiff_subset hK.1.isClosed
  by_cases hxA : x ∈ A
  · exact ⟨{x}, singleton_subset_iff.2 hxB, rfl, isPreconnected_singleton,
      ⟨x, subset_closure rfl, hxA⟩⟩
  have hAc := hA.1.isClosed
  have hAn := hA.2.nonempty
  have hd : 0 < infDist x A := (hAc.notMem_iff_infDist_pos hAn).1 hxA
  set f : E → ℝ := fun y => -infDist y A
  have hf : Continuous f := (continuous_infDist_pt A).neg
  set δ : ℕ → ℝ := fun n => infDist x A / (n + 2)
  have hδpos : ∀ n, 0 < δ n := fun n => div_pos hd (by positivity)
  have hδlt : ∀ n, δ n < infDist x A := fun n => by
    simp only [δ]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  set N : ℕ → Set E := fun n => K ∩ {y | f y ≤ -δ n}
  have hxN : ∀ n, x ∈ N n := fun n =>
    ⟨hBK hxB, show -infDist x A ≤ -δ n by linarith [hδlt n]⟩
  have hbump : ∀ n, ∃ y ∈ connectedComponentIn (N n) x, f y = -δ n := fun n => by
    obtain ⟨a, ha⟩ := hAn
    exact exists_mem_connectedComponentIn_eq_of_continuous hK.2.isPreconnected hf
      (hBK hxB) (hxN n).2 (hK.1.inter_right (isClosed_le hf continuous_const))
      ⟨a, hAK ha, by simp [f, infDist_zero_of_mem ha, (hδpos n).le]⟩
  choose y hyC hyf using hbump
  set T := ⋃ n, connectedComponentIn (N n) x
  have hNB : ∀ n, N n ⊆ closure (K \ A) := fun n z hz => by
    refine subset_closure ⟨hz.1, fun hzA => ?_⟩
    have : -infDist z A ≤ -δ n := hz.2
    rw [infDist_zero_of_mem hzA] at this
    linarith [hδpos n]
  have hTB : T ⊆ closure (K \ A) :=
    iUnion_subset fun n => (connectedComponentIn_subset _ _).trans (hNB n)
  have hTpc : IsPreconnected T :=
    isPreconnected_iUnion ⟨x, mem_iInter.2 fun n => mem_connectedComponentIn (hxN n)⟩
      fun n => isPreconnected_connectedComponentIn
  refine ⟨T, hTB, mem_iUnion.2 ⟨0, mem_connectedComponentIn (hxN 0)⟩, hTpc, ?_⟩
  -- the closure of `T` is compact; `infDist · A` attains its minimum there, which is `0`
  have hTc : IsCompact (closure T) :=
    hK.1.of_isClosed_subset isClosed_closure
      (closure_minimal (hTB.trans hBK) hK.1.isClosed)
  obtain ⟨z, hz, hmin⟩ := hTc.exists_isMinOn
    ⟨x, subset_closure (mem_iUnion.2 ⟨0, mem_connectedComponentIn (hxN 0)⟩)⟩
    (continuous_infDist_pt A).continuousOn
  refine ⟨z, hz, (hAc.mem_iff_infDist_zero hAn).2 ?_⟩
  have hle : ∀ n, infDist z A ≤ δ n := fun n => by
    have h1 := hmin (subset_closure (mem_iUnion.2 ⟨n, hyC n⟩))
    have h2 := hyf n
    simp only [f, neg_inj] at h2
    simp only [mem_setOf_eq] at h1
    linarith
  refine le_antisymm ?_ infDist_nonneg
  by_contra hpos
  push Not at hpos
  -- choose `n` with `δ n < infDist z A`
  obtain ⟨n, hn⟩ := exists_nat_gt (infDist x A / infDist z A)
  have := hle n
  simp only [δ] at this
  rw [le_div_iff₀ (by positivity)] at this
  rw [div_lt_iff₀ hpos] at hn
  nlinarith

/-- **Proper subcontinua of an indecomposable continuum are nowhere dense.** -/
theorem IsIndecomposable.not_open_subset (hK : IsIndecomposable K) (hA : IsContinuum A)
    (hAK : A ⊆ K) (hne : A ≠ K) {U : Set E} (hU : IsOpen U) (hUK : (U ∩ K).Nonempty) :
    ¬ U ∩ K ⊆ A := by
  intro hUA
  set B := closure (K \ A) with hBdef
  have hBK : B ⊆ K := closure_minimal sdiff_subset hK.1.1.isClosed
  have hAB : A ∪ B = K := by
    refine (union_subset hAK hBK).antisymm fun x hx => ?_
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · exact Or.inr (subset_closure ⟨hx, hxA⟩)
  have hUB : Disjoint U B := by
    have : Disjoint U (K \ A) := by
      rw [Set.disjoint_left]; intro z hzU hz; exact hz.2 (hUA ⟨hzU, hz.1⟩)
    exact this.closure_right hU
  have hBne : B ≠ K := by
    obtain ⟨u, huU, huK⟩ := hUK
    intro h
    exact Set.disjoint_left.1 hUB huU (h ▸ huK)
  have hKA : (K \ A).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    exact hne (hAK.antisymm h)
  have hBn : B.Nonempty := hKA.mono subset_closure
  have hBc : IsCompact B := hK.1.1.of_isClosed_subset isClosed_closure hBK
  by_cases hBpc : IsPreconnected B
  · rcases hK.2 A B hA ⟨hBc, hBn, hBpc⟩ hAB with h | h
    exacts [hne h, hBne h]
  -- `B` splits into two relatively clopen pieces
  rw [isPreconnected_closed_iff] at hBpc
  push Not at hBpc
  obtain ⟨t, t', ht, ht', hcov, ⟨b, hbB, hbt⟩, ⟨b', hbB', hbt'⟩, hdisj⟩ := hBpc
  -- every point of `B ∩ s` lies in a continuum inside `B ∩ s` meeting `A` (for `s = t, t'`)
  have piece : ∀ s s' : Set E, IsClosed s → IsClosed s' → B ⊆ s ∪ s' → B ∩ (s ∩ s') = ∅ →
      (B ∩ s).Nonempty → (B ∩ s').Nonempty →
      IsContinuum (A ∪ (B ∩ s)) ∧ A ∪ (B ∩ s) ≠ K := by
    intro s s' hs hs' hcov' hdisj' ⟨c, hcB, hcs⟩ ⟨c', hcB', hcs'⟩
    obtain ⟨a, ha⟩ := hA.2.nonempty
    have hpc : IsPreconnected (A ∪ (B ∩ s)) := by
      refine isPreconnected_of_forall a fun y hy => ?_
      rcases hy with hyA | ⟨hyB, hys⟩
      · exact ⟨A, subset_union_left, ha, hyA, hA.2.isPreconnected⟩
      obtain ⟨T, hTB, hyT, hTpc, hTA⟩ :=
        exists_preconnected_closure_meets hK.1 hA hAK hyB
      have hclB : closure T ⊆ B := closure_minimal hTB isClosed_closure
      -- `closure T` is preconnected, lies in `B ⊆ s ∪ s'` and meets `s` at `y`
      have hTs : closure T ⊆ s := by
        have hpcl := hTpc.closure
        rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpcl s s' hs hs'
          (hclB.trans hcov') (by
            rw [eq_empty_iff_forall_notMem]
            rintro z ⟨hzT, hzs, hzs'⟩
            have : z ∈ B ∩ (s ∩ s') := ⟨hclB hzT, hzs, hzs'⟩
            rw [hdisj'] at this; exact this) with h | h
        · exact h
        · exfalso
          have : y ∈ B ∩ (s ∩ s') := ⟨hyB, hys, h (subset_closure hyT)⟩
          rw [hdisj'] at this; exact this
      refine ⟨A ∪ closure T, union_subset_union_right _ (subset_inter hclB hTs),
        Or.inl ha, Or.inr (subset_closure hyT), ?_⟩
      exact hA.2.isPreconnected.union' (by rwa [inter_comm]) hTpc.closure
    refine ⟨⟨hA.1.union (hBc.inter_right hs), ⟨⟨a, Or.inl ha⟩, hpc⟩⟩, fun h => ?_⟩
    -- `c' ∈ B \ s`; points of `K \ A` near `c'` avoid `s`, but must lie in `B ∩ s`
    have hc's : c' ∉ s := fun h' => by
      have : c' ∈ B ∩ (s ∩ s') := ⟨hcB', h', hcs'⟩
      rw [hdisj'] at this; exact this
    obtain ⟨z, hzs, hzKA⟩ := mem_closure_iff.1 hcB' sᶜ hs.isOpen_compl hc's
    have hzK : z ∈ A ∪ (B ∩ s) := h ▸ hzKA.1
    rcases hzK with hzA | ⟨-, hzs'⟩
    exacts [hzKA.2 hzA, hzs hzs']
  obtain ⟨h1, h1ne⟩ := piece t t' ht ht' hcov hdisj ⟨b, hbB, hbt⟩ ⟨b', hbB', hbt'⟩
  obtain ⟨h2, h2ne⟩ := piece t' t ht' ht (by rwa [union_comm])
    (by rwa [inter_comm t' t]) ⟨b', hbB', hbt'⟩ ⟨b, hbB, hbt⟩
  have hcovK : (A ∪ (B ∩ t)) ∪ (A ∪ (B ∩ t')) = K := by
    refine (union_subset (union_subset hAK (inter_subset_left.trans hBK))
      (union_subset hAK (inter_subset_left.trans hBK))).antisymm ?_
    intro x hx
    rw [← hAB] at hx
    rcases hx with hxA | hxB
    · exact Or.inl (Or.inl hxA)
    · rcases hcov hxB with hxt | hxt'
      · exact Or.inl (Or.inr ⟨hxB, hxt⟩)
      · exact Or.inr (Or.inr ⟨hxB, hxt'⟩)
  rcases hK.2 _ _ h1 h2 hcovK with h | h
  exacts [h1ne h, h2ne h]

end Erdos910.Rudin
