import Rudin.Continuum.Defs

/-!
# Rudin 1.3: `I` is an indecomposable continuum

* Each `Γₙ*` is a compact connected set, and the `Γₙ*` decrease. So `I = ⋂ Γₙ*` is a continuum.
* A connected set inside `Γ*` that meets two links of `Γ` meets every link between them.
* At every level two of `a`, `b`, `c` lie in the two end links, and the pair rotates with
  `n mod 3`. So a connected set in `I` containing two of the three points meets every link of
  `Γₙ` for arbitrarily large `n`. The links get small, so such a closed set is all of `I`.
* If `I = A ∪ B`, one of `A`, `B` contains two of `a`, `b`, `c`, so it is all of `I`.

The points are distinct because each pair lies in the two disjoint end links at some level. So `I`
is nontrivial.
-/

open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

/-- A decreasing sequence of compact preconnected sets has a preconnected intersection. -/
theorem isPreconnected_iInter_of_antitone {K : ℕ → Set E} (hK : Antitone K)
    (hc : ∀ n, IsCompact (K n)) (hp : ∀ n, IsPreconnected (K n)) : IsPreconnected (⋂ n, K n) := by
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcov hnt hnt'
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hdisj : Disjoint ((⋂ n, K n) ∩ t) ((⋂ n, K n) ∩ t') := by
    rw [disjoint_iff_inter_eq_empty, ← hne]
    ext x; simp only [mem_inter_iff]; tauto
  have hcl : IsClosed (⋂ n, K n) := isClosed_iInter fun n => (hc n).isClosed
  obtain ⟨U, V, hU, hV, hPU, hQV, hUV⟩ := normal_separation (hcl.inter ht) (hcl.inter ht') hdisj
  -- some `K n` lies in `U ∪ V`
  have : ∃ n, K n ⊆ U ∪ V := by
    by_contra h
    push Not at h
    have hne' : ∀ n, (K n \ (U ∪ V)).Nonempty := fun n => by
      obtain ⟨x, hx, hx'⟩ := not_subset.1 (h n); exact ⟨x, hx, hx'⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => K n \ (U ∪ V)) (fun n => sdiff_subset_sdiff_left (hK (Nat.le_succ n))) hne'
      ((hc 0).diff (hU.union hV)) (fun n => (hc n).isClosed.sdiff (hU.union hV))
    have hxK : x ∈ ⋂ n, K n := mem_iInter.2 fun n => (mem_iInter.1 hx n).1
    have hxUV : x ∉ U ∪ V := (mem_iInter.1 hx 0).2
    rcases hcov hxK with h | h
    · exact hxUV (Or.inl (hPU ⟨hxK, h⟩))
    · exact hxUV (Or.inr (hQV ⟨hxK, h⟩))
  obtain ⟨n, hn⟩ := this
  obtain ⟨x, hx⟩ := hnt
  obtain ⟨y, hy⟩ := hnt'
  obtain ⟨z, hz, hzU, hzV⟩ := hp n U V hU hV hn ⟨x, mem_iInter.1 hx.1 n, hPU hx⟩
    ⟨y, mem_iInter.1 hy.1 n, hQV hy⟩
  exact hUV.le_bot ⟨hzU, hzV⟩

namespace Chain

variable (Γ : Chain E)

theorem isCompact_link {i : ℕ} (hi : i < Γ.len) : IsCompact (Γ.link i) := by
  obtain ⟨f, hf, -, hrange⟩ := Γ.isTwoCell i hi
  rw [← hrange]
  exact isCompact_range hf

theorem isConnected_link {i : ℕ} (hi : i < Γ.len) : IsConnected (Γ.link i) := by
  obtain ⟨f, hf, -, hrange⟩ := Γ.isTwoCell i hi
  rw [← hrange]
  exact isConnected_range hf

theorem isClosed_link {i : ℕ} (hi : i < Γ.len) : IsClosed (Γ.link i) := (Γ.isCompact_link hi).isClosed

theorem disjoint_link {i j : ℕ} (hj : j < Γ.len) (hij : i + 1 < j) : Disjoint (Γ.link i) (Γ.link j) := by
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty,
    Γ.inter_nonempty_iff i (by omega) j hj]
  omega

theorem isCompact_star : IsCompact Γ.star :=
  (finite_lt_nat Γ.len).isCompact_biUnion fun _ hi => Γ.isCompact_link hi

theorem isPreconnected_star (h : 0 < Γ.len) : IsPreconnected Γ.star := by
  have : Γ.star = ⋃ n, Γ.link (min n (Γ.len - 1)) := by
    apply Subset.antisymm
    · refine iUnion₂_subset fun i hi => ?_
      rw [show i = min i (Γ.len - 1) by omega]
      exact subset_iUnion (fun n => Γ.link (min n (Γ.len - 1))) i
    · exact iUnion_subset fun n => subset_iUnion₂ (s := fun i (_ : i < Γ.len) => Γ.link i)
        (min n (Γ.len - 1)) (by omega)
  rw [this]
  refine IsPreconnected.iUnion_of_chain (fun n => (Γ.isConnected_link (by omega)).isPreconnected)
    fun n => ?_
  rw [Order.succ_eq_add_one]
  by_cases hn : n + 1 ≤ Γ.len - 1
  · rw [min_eq_left (by omega), min_eq_left hn]
    exact (Γ.inter_nonempty_iff n (by omega) (n + 1) (by omega)).2 (by omega)
  · rw [min_eq_right (by omega), min_eq_right (by omega), inter_self]
    exact (Γ.isConnected_link (by omega)).nonempty

/-- A preconnected subset of `Γ*` meeting two links meets every link between them. -/
theorem inter_link_nonempty {C : Set E} (hC : IsPreconnected C) (hCs : C ⊆ Γ.star) {i j k : ℕ}
    (hj : j < Γ.len) (hik : i ≤ k) (hkj : k ≤ j) (hi' : (C ∩ Γ.link i).Nonempty)
    (hj' : (C ∩ Γ.link j).Nonempty) : (C ∩ Γ.link k).Nonempty := by
  by_contra hk
  rw [not_nonempty_iff_eq_empty] at hk
  have hik' : i < k := lt_of_le_of_ne hik fun h => by rw [h, hk] at hi'; exact hi'.ne_empty rfl
  have hkj' : k < j := lt_of_le_of_ne hkj fun h => by rw [← h, hk] at hj'; exact hj'.ne_empty rfl
  set F₁ := ⋃ l ∈ Finset.range k, Γ.link l
  set F₂ := ⋃ l ∈ Finset.Ioo k Γ.len, Γ.link l
  have hF₁ : IsClosed F₁ := isClosed_biUnion_finset fun l hl =>
    Γ.isClosed_link (by simp at hl; omega)
  have hF₂ : IsClosed F₂ := isClosed_biUnion_finset fun l hl =>
    Γ.isClosed_link (by simp at hl; omega)
  rw [isPreconnected_closed_iff] at hC
  have hcov : C ⊆ F₁ ∪ F₂ := by
    intro x hx
    obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 (hCs hx)
    rcases lt_trichotomy l k with h | rfl | h
    · exact Or.inl (mem_biUnion (Finset.mem_range.2 h) hxl)
    · exact absurd (⟨x, hx, hxl⟩ : (C ∩ Γ.link l).Nonempty) (by rw [hk]; simp)
    · exact Or.inr (mem_biUnion (Finset.mem_Ioo.2 ⟨h, hl⟩) hxl)
  have h₁ : (C ∩ F₁).Nonempty := by
    obtain ⟨x, hx, hxi⟩ := hi'
    exact ⟨x, hx, mem_biUnion (Finset.mem_range.2 hik') hxi⟩
  have h₂ : (C ∩ F₂).Nonempty := by
    obtain ⟨x, hx, hxj⟩ := hj'
    exact ⟨x, hx, mem_biUnion (Finset.mem_Ioo.2 ⟨hkj', hj⟩) hxj⟩
  obtain ⟨x, hxC, hx₁, hx₂⟩ := hC F₁ F₂ hF₁ hF₂ hcov h₁ h₂
  simp only [F₁, F₂, mem_iUnion, Finset.mem_range, Finset.mem_Ioo] at hx₁ hx₂
  obtain ⟨l, hl, hxl⟩ := hx₁
  obtain ⟨l', ⟨hl', hl'len⟩, hxl'⟩ := hx₂
  exact (Γ.disjoint_link hl'len (by omega)).le_bot ⟨hxl, hxl'⟩

variable {Γ}

theorem IsType.three_le {x y z : E} (h : Γ.IsType x y z) : 3 ≤ Γ.len := by
  obtain ⟨-, i, hi, hil, -⟩ := h
  omega

theorem IsType.ends {x y z : E} (h : Γ.IsType x y z) :
    (x ∈ Γ.link 0 ∧ z ∈ Γ.link (Γ.len - 1)) ∨ (z ∈ Γ.link 0 ∧ x ∈ Γ.link (Γ.len - 1)) := by
  rcases h.1 with ⟨hx, hz⟩ | ⟨hz, hx⟩
  · exact Or.inl ⟨interior_subset hx, interior_subset hz⟩
  · exact Or.inr ⟨interior_subset hz, interior_subset hx⟩

theorem IsType.ne {x y z : E} (h : Γ.IsType x y z) : x ≠ z := by
  have h3 := h.three_le
  have hd := Γ.disjoint_link (i := 0) (j := Γ.len - 1) (by omega) (by omega)
  rintro rfl
  rcases h.ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hd.le_bot ⟨h1, h2⟩
  · exact hd.le_bot ⟨h1, h2⟩

/-- A preconnected subset of `Γ*` containing the two end points of a type meets every link. -/
theorem IsType.inter_link_nonempty {x y z : E} (h : Γ.IsType x y z) {C : Set E}
    (hC : IsPreconnected C) (hCs : C ⊆ Γ.star) (hx : x ∈ C) (hz : z ∈ C) {k : ℕ}
    (hk : k < Γ.len) : (C ∩ Γ.link k).Nonempty := by
  have h3 := h.three_le
  have key : ∀ {p q : E}, p ∈ C → q ∈ C → p ∈ Γ.link 0 → q ∈ Γ.link (Γ.len - 1) →
      (C ∩ Γ.link k).Nonempty := fun hp hq hp0 hq1 =>
    Γ.inter_link_nonempty hC hCs (i := 0) (j := Γ.len - 1) (by omega) (Nat.zero_le k) (by omega)
      ⟨_, hp, hp0⟩ ⟨_, hq, hq1⟩
  rcases h.ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key hx hz h1 h2
  · exact key hz hx h1 h2

end Chain

namespace RudinSeq

variable (Q : RudinSeq E)

theorem type_mod (N : ℕ) : (Q.Γ (3 * N)).IsType Q.a Q.b Q.c ∧
    (Q.Γ (3 * N + 1)).IsType Q.b Q.c Q.a ∧ (Q.Γ (3 * N + 2)).IsType Q.c Q.a Q.b := by
  have h0 := Q.type (3 * N)
  have h1 := Q.type (3 * N + 1)
  have h2 := Q.type (3 * N + 2)
  unfold CycType at h0 h1 h2
  rw [show 3 * N % 3 = 0 by omega] at h0
  rw [show (3 * N + 1) % 3 = 1 by omega] at h1
  rw [show (3 * N + 2) % 3 = 2 by omega] at h2
  exact ⟨h0, h1, h2⟩

theorem three_le_len (n : ℕ) : 3 ≤ (Q.Γ n).len := by
  have h := Q.type n
  unfold CycType at h
  split at h <;> exact h.three_le

theorem star_antitone : Antitone fun n => (Q.Γ n).star :=
  antitone_nat_of_succ_le fun n => (Q.nested n).trans interior_subset

theorem I_subset_star (n : ℕ) : Q.I ⊆ (Q.Γ n).star := iInter_subset _ n

theorem isCompact_I : IsCompact Q.I :=
  (Q.Γ 0).isCompact_star.of_isClosed_subset
    (isClosed_iInter fun n => (Q.Γ n).isCompact_star.isClosed) (Q.I_subset_star 0)

theorem abc_mem_I : Q.a ∈ Q.I ∧ Q.b ∈ Q.I ∧ Q.c ∈ Q.I := by
  have mem : ∀ {n : ℕ} {x y z : E}, (Q.Γ n).IsType x y z →
      x ∈ (Q.Γ n).star ∧ y ∈ (Q.Γ n).star ∧ z ∈ (Q.Γ n).star := by
    intro n x y z h
    have h3 := h.three_le
    have hends := h.ends
    obtain ⟨-, i, hi, hil, hy⟩ := h
    have hstar : ∀ {m : ℕ}, m < (Q.Γ n).len → (Q.Γ n).link m ⊆ (Q.Γ n).star :=
      fun hm => subset_iUnion₂ (s := fun i (_ : i < (Q.Γ n).len) => (Q.Γ n).link i) _ hm
    have h0 := @hstar 0 (by omega)
    have h1 := @hstar ((Q.Γ n).len - 1) (by omega)
    refine ⟨?_, hstar (by omega) (interior_subset hy), ?_⟩
    · rcases hends with ⟨hx, -⟩ | ⟨-, hx⟩
      exacts [h0 hx, h1 hx]
    · rcases hends with ⟨-, hz⟩ | ⟨hz, -⟩
      exacts [h1 hz, h0 hz]
  refine ⟨mem_iInter.2 fun n => ?_, mem_iInter.2 fun n => ?_, mem_iInter.2 fun n => ?_⟩ <;>
  · have h := Q.type n
    unfold CycType at h
    split at h
    · have := mem h; tauto
    · have := mem h; tauto
    · have := mem h; tauto

theorem isConnected_I : IsConnected Q.I :=
  ⟨⟨Q.a, Q.abc_mem_I.1⟩, isPreconnected_iInter_of_antitone Q.star_antitone
    (fun n => (Q.Γ n).isCompact_star)
    (fun n => (Q.Γ n).isPreconnected_star (by have := Q.three_le_len n; omega))⟩

theorem isContinuum_I : IsContinuum Q.I := ⟨Q.isCompact_I, Q.isConnected_I⟩

/-- A closed subset of `I` meeting every link of `Γₙ`, for arbitrarily large `n`, is `I`. -/
theorem I_subset_of_forall_link {C : Set E} (hC : IsClosed C)
    (h : ∀ N, ∃ n ≥ N, ∀ i < (Q.Γ n).len, (C ∩ (Q.Γ n).link i).Nonempty) : Q.I ⊆ C := by
  intro x hx
  rw [← hC.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn, hall⟩ := h N
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (Q.I_subset_star n hx)
  obtain ⟨y, hyC, hyi⟩ := hall i hi
  refine ⟨y, hyC, lt_of_le_of_lt (dist_le_diam_of_mem ((Q.Γ n).isCompact_link hi).isBounded hxi hyi)
    (lt_of_lt_of_le (Q.diam_lt n i hi) ?_)⟩
  refine le_trans ?_ hN.le
  gcongr

/-- A closed preconnected subset of `I` that contains two of `a`, `b`, `c` is `I`. -/
theorem eq_I_of_two {C : Set E} (hC : IsClosed C) (hpc : IsPreconnected C) (hCI : C ⊆ Q.I)
    (h : (Q.a ∈ C ∧ Q.b ∈ C) ∨ (Q.b ∈ C ∧ Q.c ∈ C) ∨ (Q.a ∈ C ∧ Q.c ∈ C)) : C = Q.I := by
  refine Subset.antisymm hCI (Q.I_subset_of_forall_link hC fun N => ?_)
  have hCs : ∀ n, C ⊆ (Q.Γ n).star := fun n => hCI.trans (Q.I_subset_star n)
  rcases h with ⟨ha, hb⟩ | ⟨hb, hc⟩ | ⟨ha, hc⟩
  · exact ⟨3 * N + 1, by omega, fun i hi =>
      (Q.type_mod N).2.1.inter_link_nonempty hpc (hCs _) hb ha hi⟩
  · exact ⟨3 * N + 2, by omega, fun i hi =>
      (Q.type_mod N).2.2.inter_link_nonempty hpc (hCs _) hc hb hi⟩
  · exact ⟨3 * N, by omega, fun i hi =>
      (Q.type_mod N).1.inter_link_nonempty hpc (hCs _) ha hc hi⟩

/-- **Rudin 1.3.** `I` is an indecomposable continuum. -/
theorem isIndecomposable_I : IsIndecomposable Q.I := by
  refine ⟨Q.isContinuum_I, fun A B hA hB hAB => ?_⟩
  have hAI : A ⊆ Q.I := hAB ▸ subset_union_left
  have hBI : B ⊆ Q.I := hAB ▸ subset_union_right
  have hA' := Q.eq_I_of_two hA.1.isClosed hA.2.isPreconnected hAI
  have hB' := Q.eq_I_of_two hB.1.isClosed hB.2.isPreconnected hBI
  obtain ⟨ha, hb, hc⟩ := Q.abc_mem_I
  rw [← hAB] at ha hb hc
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> tauto

/-- `a`, `b`, `c` are distinct. -/
theorem abc_ne : Q.a ≠ Q.b ∧ Q.b ≠ Q.c ∧ Q.a ≠ Q.c :=
  ⟨((Q.type_mod 0).2.1.ne).symm, ((Q.type_mod 0).2.2.ne).symm, (Q.type_mod 0).1.ne⟩

/-- `I` has more than one point. -/
theorem nontrivial_I : Q.I.Nontrivial :=
  ⟨Q.a, Q.abc_mem_I.1, Q.c, Q.abc_mem_I.2.2, Q.abc_ne.2.2⟩

end RudinSeq

end Erdos910.Rudin
