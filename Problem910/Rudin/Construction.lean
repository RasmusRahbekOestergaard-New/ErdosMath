import Rudin.Interface

/-!
# Rudin's construction, §3–4: the transfinite induction and the proof that `M` works

Given a `RudinContinuum` in a separable metric space of cardinality at most `𝔠`, and assuming
the continuum hypothesis, we build Rudin's set `M = ⋃_{α < ω₁} A_α` and prove:

* `M` is connected and has at least two points;
* if `N ⊆ M` is connected with at least two points, then `M \ N` is countable.
-/

open Set Metric Topology Cardinal Ordinal Order

namespace Erdos910.Rudin

/-! ### Condensation points -/

/-- In a second countable space, all but countably many points `y` of a set `Y` are
condensation points of `Y`: every open neighbourhood of `y` meets `Y` uncountably. -/
theorem exists_countable_condensation {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (Y : Set X) :
    ∃ C ⊆ Y, C.Countable ∧ ∀ y ∈ Y \ C, ∀ U, IsOpen U → y ∈ U → ¬ (U ∩ Y).Countable := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis X
  set v := {U ∈ b | (U ∩ Y).Countable}
  refine ⟨⋃ U ∈ v, U ∩ Y, iUnion₂_subset fun _ _ => inter_subset_right,
    (hbc.mono (sep_subset _ _)).biUnion fun U hU => hU.2, ?_⟩
  rintro y ⟨hyY, hyC⟩ U hU hyU hUc
  obtain ⟨U', hU'b, hyU', hU'U⟩ := hb.exists_subset_of_mem_open hyU hU
  exact hyC (mem_iUnion₂.2 ⟨U', ⟨hU'b, hUc.mono (inter_subset_inter_left _ hU'U)⟩, hyU', hyY⟩)

/-! ### Cardinality bounds -/

section Card

variable {X : Type} [MetricSpace X] [TopologicalSpace.SeparableSpace X]

theorem mk_countable_sets_le (hX : #X ≤ 𝔠) : #{t : Set X // #t ≤ ℵ₀} ≤ 𝔠 := by
  refine (mk_bounded_set_le X ℵ₀).trans ?_
  calc max #X ℵ₀ ^ ℵ₀ ≤ 𝔠 ^ ℵ₀ :=
        power_le_power_right (max_le hX aleph0_le_continuum)
    _ = 𝔠 := continuum_power_aleph0

theorem mk_closed_sets_le (hX : #X ≤ 𝔠) : #{F : Set X // IsClosed F} ≤ 𝔠 := by
  refine le_trans ?_ (mk_countable_sets_le hX)
  refine mk_le_of_surjective (f := fun t => ⟨closure t.1, isClosed_closure⟩) ?_
  rintro ⟨F, hF⟩
  obtain ⟨t, htF, htc, hFt⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace F).exists_countable_dense_subset
  exact ⟨⟨t, le_aleph0_iff_set_countable.2 htc⟩,
    Subtype.ext (le_antisymm (closure_minimal htF hF) hFt)⟩

end Card

namespace RudinContinuum

variable {E : Type} [MetricSpace E] (R : RudinContinuum E)

theorem mk_tgt_le [TopologicalSpace.SeparableSpace E] (hE : #E ≤ 𝔠) : #R.Tgt ≤ 𝔠 := by
  have h1 : #{B // B ∈ R.𝔅} ≤ 𝔠 :=
    le_trans (mk_le_of_injective (f := fun B : {B // B ∈ R.𝔅} =>
      (⟨B.1, le_aleph0_iff_set_countable.2 B.2.1⟩ : {t : Set E // #t ≤ ℵ₀}))
      (by intro B B' h; simp only [Subtype.mk.injEq] at h; exact Subtype.ext h)) (mk_countable_sets_le hE)
  have h2 : #{S // S ∈ R.𝒮} ≤ 𝔠 :=
    le_trans (mk_le_of_injective (f := fun S : {S // S ∈ R.𝒮} =>
      (⟨S.1, (R.𝒮_sep S.1 S.2).1⟩ : {F : Set E // IsClosed F}))
      (by intro S S' h; simp only [Subtype.mk.injEq] at h; exact Subtype.ext h)) (mk_closed_sets_le hE)
  rw [mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact add_le_of_le aleph0_le_continuum h1 h2

instance : Nonempty R.Tgt :=
  ⟨Sum.inl ⟨∅, countable_empty, empty_subset _, fun _ h => absurd h (notMem_empty _)⟩⟩

/-! ### The recursion -/

theorem add_one_lt_ω₁ {α : Ordinal.{0}} (h : α < ω₁) : α + 1 < ω₁ := by
  rw [← Order.succ_eq_add_one]
  rw [← ord_aleph] at h ⊢
  exact (isSuccLimit_ord aleph0_lt_aleph_one.le).succ_lt h

theorem countable_Iio {β : Ordinal.{0}} (h : β < ω₁) : (Iio β).Countable := by
  rw [← le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, ← lift_aleph0.{1, 0}, Cardinal.lift_le]
  rw [← ord_aleph] at h
  exact lt_aleph_one_iff.1 (lt_ord.1 h)

/-- Under CH there is an enumeration of the targets, indexed by the countable ordinals,
in which every target occurs. -/
theorem exists_enum [TopologicalSpace.SeparableSpace E] (hE : #E ≤ 𝔠) (hCH : (ℵ₁ : Cardinal.{0}) = 𝔠) :
    ∃ g : Ordinal.{0} → R.Tgt, ∀ t, ∃ α < ω₁, g α = t := by
  have hle : lift.{1} #R.Tgt ≤ lift.{0} #(Iio ω₁) := by
    rw [Cardinal.lift_uzero, Cardinal.mk_Iio_ordinal, ← ord_aleph, card_ord, Cardinal.lift_le, hCH]
    exact R.mk_tgt_le hE
  obtain ⟨e⟩ := lift_mk_le'.1 hle
  classical
  refine ⟨fun α => if h : ∃ t, (e t : Ordinal) = α then Classical.choose h
    else Classical.arbitrary _, fun t => ⟨e t, (e t).2, ?_⟩⟩
  have h : ∃ t', (e t' : Ordinal) = e t := ⟨t, rfl⟩
  simp only [dif_pos h]
  exact e.injective (Subtype.ext (Classical.choose_spec h))

variable {R}

open Classical in
/-- One step of the induction: any successor data satisfying the specification. -/
noncomputable def step (t : R.Tgt) (s : St E) : St E :=
  if h : ∃ s', R.Inv s' ∧ Mono s s' ∧ R.Handled t s s' then Classical.choose h else s

theorem step_spec {s : St E} (hs : R.Inv s) (t : R.Tgt) :
    R.Inv (step t s) ∧ Mono s (step t s) ∧ R.Handled t s (step t s) := by
  rw [step, dif_pos (exists_good hs t)]
  exact Classical.choose_spec (exists_good hs t)

variable (R)

/-- Rudin's data `(A_β, Z_β, 𝒦_β)` for every ordinal `β`. -/
noncomputable def stage (g : Ordinal.{0} → R.Tgt) (o : Ordinal.{0}) : St E :=
  Ordinal.limitRecOn o R.init (fun α s => step (g α) s)
    (fun β _ f => ⟨⋃ α, ⋃ h : α < β, (f α h).A, ⋃ α, ⋃ h : α < β, (f α h).Z,
      ⋃ α, ⋃ h : α < β, (f α h).𝒦⟩)

variable {R} (g : Ordinal.{0} → R.Tgt)

theorem stage_zero : R.stage g 0 = R.init := by simp [stage]

theorem stage_add_one (α : Ordinal.{0}) : R.stage g (α + 1) = step (g α) (R.stage g α) := by
  simp [stage]

theorem stage_limit {β : Ordinal.{0}} (hβ : IsSuccLimit β) :
    R.stage g β = ⟨⋃ α, ⋃ _ : α < β, (R.stage g α).A, ⋃ α, ⋃ _ : α < β, (R.stage g α).Z,
      ⋃ α, ⋃ _ : α < β, (R.stage g α).𝒦⟩ := by
  rw [stage, limitRecOn_limit _ _ _ _ hβ]
  rfl

/-- The induction hypotheses hold at every countable stage, and the data are monotone. -/
theorem stage_inv : ∀ β < ω₁, R.Inv (R.stage g β) ∧ ∀ α ≤ β, Mono (R.stage g α) (R.stage g β) := by
  intro β
  induction β using Ordinal.induction with
  | h β ih =>
  intro hβ
  rcases zero_or_succ_or_isSuccLimit β with rfl | ⟨γ, rfl⟩ | hlim
  · refine ⟨by rw [stage_zero]; exact R.inv_init, fun α hα => ?_⟩
    rw [nonpos_iff_eq_zero.1 hα]
    exact Mono.refl _
  · rw [Order.succ_eq_add_one] at hβ ih ⊢
    have hγ : γ < γ + 1 := lt_add_one γ
    obtain ⟨hinv, hmono⟩ := ih γ hγ (hγ.trans hβ)
    obtain ⟨hinv', hmono', -⟩ := step_spec hinv (g γ)
    rw [stage_add_one]
    refine ⟨hinv', fun α hα => ?_⟩
    rcases hα.lt_or_eq with hα | rfl
    · exact (hmono α (Order.lt_add_one_iff.1 hα)).trans hmono'
    · rw [stage_add_one]; exact Mono.refl _
  · have hpos : 0 < β := hlim.bot_lt
    have IH : ∀ α < β, R.Inv (R.stage g α) := fun α h => (ih α h (h.trans hβ)).1
    have MO : ∀ α < β, ∀ α' ≤ α, Mono (R.stage g α') (R.stage g α) :=
      fun α h => (ih α h (h.trans hβ)).2
    have hcI : (Iio β).Countable := countable_Iio hβ
    have hcount : ∀ f : Ordinal.{0} → Set E, (∀ α < β, (f α).Countable) →
        (⋃ α, ⋃ _ : α < β, f α).Countable := by
      intro f hf
      have : (⋃ α, ⋃ _ : α < β, f α) = ⋃ α ∈ Iio β, f α := rfl
      rw [this]
      exact hcI.biUnion fun α h => hf α h
    have hcount' : ∀ f : Ordinal.{0} → Set (Set E), (∀ α < β, (f α).Countable) →
        (⋃ α, ⋃ _ : α < β, f α).Countable := by
      intro f hf
      have : (⋃ α, ⋃ _ : α < β, f α) = ⋃ α ∈ Iio β, f α := rfl
      rw [this]
      exact hcI.biUnion fun α h => hf α h
    rw [stage_limit g hlim]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun α hα => ?_⟩
    · exact iUnion₂_subset fun α h => (IH α h).sub
    · rw [disjoint_left]
      intro x hxA hxZ
      obtain ⟨γ, hγ, hxγ⟩ := mem_iUnion₂.1 hxA
      obtain ⟨δ, hδ, hxδ⟩ := mem_iUnion₂.1 hxZ
      have hμ : max γ δ < β := max_lt hγ hδ
      exact disjoint_left.1 (IH _ hμ).h1 ((MO _ hμ γ (le_max_left _ _)).A hxγ)
        ((MO _ hμ δ (le_max_right _ _)).Z hxδ)
    · intro p hp
      obtain ⟨γ, hγ, hpγ⟩ := mem_iUnion₂.1 hp
      exact ((IH γ hγ).h2 p hpγ).trans (subset_iUnion₂_of_subset γ hγ subset_rfl)
    · exact hcount _ fun α h => (IH α h).h3
    · exact hcount' _ fun α h => (IH α h).h4c
    · intro x hx
      obtain ⟨γ, hγ, hxγ⟩ := mem_iUnion₂.1 hx
      obtain ⟨K, hK, hxK⟩ := (IH γ hγ).h4 hxγ
      exact ⟨K, mem_iUnion₂.2 ⟨γ, hγ, hK⟩, hxK⟩
    · exact (IH 0 hpos).bad.trans (subset_iUnion₂_of_subset 0 hpos subset_rfl)
    · intro S hS K hK
      obtain ⟨γ, hγ, hKγ⟩ := mem_iUnion₂.1 hK
      rcases (IH γ hγ).h5 S hS K hKγ with h | h
      · exact Or.inl (h.mono (inter_subset_inter_right _
          (subset_iUnion₂_of_subset γ hγ subset_rfl)))
      · exact Or.inr h
    · rcases hα.lt_or_eq with hα | rfl
      · exact ⟨subset_iUnion₂_of_subset α hα subset_rfl,
          subset_iUnion₂_of_subset α hα subset_rfl, subset_iUnion₂_of_subset α hα subset_rfl⟩
      · rw [stage_limit g hlim]; exact Mono.refl _

/-! ### §4: the set `M` -/

variable (R)

/-- Rudin's set `M = ⋃_{α < ω₁} A_α`. -/
noncomputable def M : Set E := ⋃ α, ⋃ _ : α < ω₁, (R.stage g α).A

variable {R}

theorem M_subset : R.M g ⊆ R.I :=
  iUnion₂_subset fun α h => (stage_inv g α h).1.sub

theorem M_disjoint_Z {α : Ordinal.{0}} (hα : α < ω₁) : Disjoint (R.M g) (R.stage g α).Z := by
  rw [disjoint_left]
  intro x hx hxZ
  obtain ⟨γ, hγ, hxγ⟩ := mem_iUnion₂.1 hx
  have hμ : max γ α < ω₁ := max_lt hγ hα
  have := stage_inv g _ hμ
  exact disjoint_left.1 this.1.h1 ((this.2 γ (le_max_left _ _)).A hxγ)
    ((this.2 α (le_max_right _ _)).Z hxZ)

theorem M_eq_of_mem_composant {p q : E} (hp : p ∈ R.M g) (hq : q ∈ R.M g)
    (hqp : q ∈ composant R.I p) : q = p := by
  obtain ⟨γ, hγ, hpγ⟩ := mem_iUnion₂.1 hp
  obtain ⟨δ, hδ, hqδ⟩ := mem_iUnion₂.1 hq
  have hμ : max γ δ < ω₁ := max_lt hγ hδ
  have hinv := stage_inv g _ hμ
  have hp' := (hinv.2 γ (le_max_left _ _)).A hpγ
  have hq' := (hinv.2 δ (le_max_right _ _)).A hqδ
  by_contra hne
  exact disjoint_left.1 hinv.1.h1 hq' (hinv.1.h2 p hp' ⟨hqp, hne⟩)

theorem M_countable_inter_composant (p : E) : (R.M g ∩ composant R.I p).Countable := by
  refine Set.Subsingleton.countable fun x hx y hy => ?_
  have hyx : y ∈ composant R.I x := by
    rw [composant_eq_of_mem R.indec R.nontrivial hx.2]; exact hy.2
  exact (M_eq_of_mem_composant g hx.1 hy.1 hyx).symm

variable {g}

theorem M_inter_𝒮 (hg : ∀ t, ∃ α < ω₁, g α = t) {S : Set E} (hS : S ∈ R.𝒮) :
    (S ∩ R.M g).Nonempty := by
  obtain ⟨α, hα, hgα⟩ := hg (Sum.inr ⟨S, hS⟩)
  have h := (step_spec (stage_inv g α hα).1 (g α)).2.2
  rw [hgα] at h
  obtain ⟨x, hxS, hxA⟩ := h
  refine ⟨x, hxS, mem_iUnion₂.2 ⟨α + 1, add_one_lt_ω₁ hα, ?_⟩⟩
  rw [stage_add_one, hgα]
  exact hxA

theorem M_inter_separator (hg : ∀ t, ∃ α < ω₁, g α = t) {F : Set E}
    (hF : IsSeparator R.I F) : (R.M g ∩ F).Nonempty := by
  obtain ⟨S, hS, hSF⟩ := R.𝒮_cofinal F hF
  obtain ⟨x, hxS, hxM⟩ := M_inter_𝒮 hg hS
  exact ⟨x, hxM, hSF hxS⟩

theorem isPreconnected_M (hg : ∀ t, ∃ α < ω₁, g α = t) : IsPreconnected (R.M g) :=
  isPreconnected_of_forall_separator R.indec.1.1.isClosed (M_subset g)
    fun _ hF => M_inter_separator hg hF

theorem M_nontrivial (hg : ∀ t, ∃ α < ω₁, g α = t) : (R.M g).Nontrivial := by
  obtain ⟨S, T, hS, hT, hST⟩ := R.two_disjoint
  obtain ⟨x, hxM, hxS⟩ := M_inter_separator hg hS
  obtain ⟨y, hyM, hyT⟩ := M_inter_separator hg hT
  exact ⟨x, hxM, y, hyM, fun h => disjoint_left.1 hST hxS (h ▸ hyT)⟩

/-- **§4 of Rudin's paper.** If `N ⊆ M` is connected and has at least two points, then
`M \ N` is countable. -/
theorem countable_M_diff [TopologicalSpace.SeparableSpace E]
    (hg : ∀ t, ∃ α < ω₁, g α = t) {N : Set E} (hNM : N ⊆ R.M g) (hN : IsConnected N)
    (hNt : N.Nontrivial) : (R.M g \ N).Countable := by
  by_contra hunc
  set Y := R.M g \ N
  obtain ⟨C, hCY, hCc, hcond⟩ := exists_countable_condensation Y
  set P := Y \ C
  have hPne : P.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    exact hunc (hCc.mono h)
  obtain ⟨B, hBP, hBc, hPB⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace P).exists_countable_dense_subset
  have hBM : B ⊆ R.M g := hBP.trans (sdiff_subset.trans sdiff_subset)
  have hB𝔅 : B ∈ R.𝔅 :=
    ⟨hBc, hBM.trans (M_subset g), fun p hp q hq hqp => M_eq_of_mem_composant g (hBM hp) (hBM hq) hqp⟩
  have hBne : B.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    obtain ⟨x, hx⟩ := hPne
    have := hPB hx
    rw [h, closure_empty] at this
    exact this
  obtain ⟨α, hα, hgα⟩ := hg (Sum.inl ⟨B, hB𝔅⟩)
  have hBZ : B \ (R.stage g α).Z = B :=
    sdiff_eq_left.2 ((M_disjoint_Z g hα).mono_left hBM)
  have hα1 := add_one_lt_ω₁ hα
  have hMZ := M_disjoint_Z g hα1
  have h := (step_spec (stage_inv g α hα).1 (g α)).2.2
  have hst : R.stage g (α + 1) = step (Sum.inl ⟨B, hB𝔅⟩) (R.stage g α) := by
    rw [stage_add_one, hgα]
  rw [hgα] at h
  simp only [Handled, hBZ] at h
  rw [← hst] at h
  rcases h hBne with ⟨T, hT, hTZ⟩ | ⟨W, hWB, hWZ⟩
  · -- Case 2(i): `N` misses the separating set `T`, but is dense in `I`
    have hdense := closure_eq_of_countable_inter_composant R.indec.1 (M_subset g)
      (M_countable_inter_composant g) hNM hN.isPreconnected hNt
    obtain ⟨x, hxN, hxT⟩ := inter_separator_nonempty_of_isPreconnected hN.isPreconnected
      (hNM.trans (M_subset g)) hdense.symm.subset hT
    have hxB : x ∉ B := fun h => (hBP h).1.2 hxN
    exact disjoint_left.1 hMZ (hNM hxN) (hTZ ⟨hxT, hxB⟩)
  · -- Case 2(ii): `W ∩ closure B` contains a point of `M` outside `A_α`
    obtain ⟨b, hbW, hbB⟩ := hWB
    obtain ⟨O, hO, hWO⟩ := R.sec_open W
    rw [hWO] at hbW hWZ
    have hbP := hBP hbB
    have hOY : ¬ (O ∩ Y).Countable := hcond b hbP O hO hbW.2
    have hsub : ¬ O ∩ Y ⊆ C ∪ (R.stage g α).A := fun h =>
      hOY ((hCc.union (stage_inv g α hα).1.h3).mono h)
    obtain ⟨x, ⟨hxO, hxY⟩, hx⟩ := not_subset.1 hsub
    have hxP : x ∈ P := ⟨hxY, fun h => hx (Or.inl h)⟩
    have hxW : x ∈ (R.I ∩ O) ∩ closure B :=
      ⟨⟨M_subset g hxY.1, hxO⟩, hPB hxP⟩
    exact disjoint_left.1 hMZ hxY.1 (hWZ ⟨hxW, fun h => hx (Or.inr h)⟩)

/-- **Rudin's theorem, from the interface.** Assuming CH, a `RudinContinuum` in a separable
metric space of cardinality at most `𝔠` contains a connected set `M` with at least two
points such that `M \ N` is countable for every connected `N ⊆ M` with at least two points. -/
theorem exists_rudin_set [TopologicalSpace.SeparableSpace E] (R : RudinContinuum E)
    (hE : #E ≤ 𝔠) (hCH : (ℵ₁ : Cardinal.{0}) = 𝔠) :
    ∃ M ⊆ R.I, IsConnected M ∧ M.Nontrivial ∧
      ∀ N ⊆ M, IsConnected N → N.Nontrivial → (M \ N).Countable := by
  obtain ⟨g, hg⟩ := R.exists_enum hE hCH
  exact ⟨R.M g, M_subset g, ⟨(M_nontrivial hg).nonempty, isPreconnected_M hg⟩,
    M_nontrivial hg, fun N hNM hN hNt => countable_M_diff hg hNM hN hNt⟩

end RudinContinuum

end Erdos910.Rudin
