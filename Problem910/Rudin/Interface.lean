import Rudin.Composants

/-!
# Rudin's construction, §3: the interface and one induction step

We isolate exactly what §3–4 of Rudin's paper use about her continuum `I` (§1–2 of the paper)
in the structure `RudinContinuum`. Its fields are Rudin's Lemmas 1, 3, 4 and the claim proved
inside Case 2(ii) of §3 (here `lemma5`), together with elementary facts.

Then we prove that one step of Rudin's transfinite induction preserves the induction
hypotheses H1–H5 (`exists_good`).

Reference: M. E. Rudin, *A connected subset of the plane*, Fund. Math. 46 (1958), 15–24.
-/

open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

/-- Rudin's "every section `U ∈ G(S)` contains a section `V ∈ G(S)` such that `S ∩ V ∩ K = ∅`". -/
def Shrinks {ι : Type} (c : ι → Set E) (G : Set E → Set ι) (S K : Set E) : Prop :=
  ∀ U ∈ G S, ∃ V ∈ G S, c V ⊆ c U ∧ S ∩ c V ∩ K = ∅

/-- What §3–4 of Rudin's paper use about the continuum `I` of §1–2.

* `Sct` is the type of sections (with their defining data) and `carrier U` the set of points of
  `U`; `IsStrip X U` means `X` is a strip of `U`, and `G S` is Rudin's `G(S)`.
* `bad` stands for the three points `a, b, c`.
* `𝒮` is the collection of separating sets of Lemma 4. -/
structure RudinContinuum (E : Type) [MetricSpace E] where
  I : Set E
  indec : IsIndecomposable I
  nontrivial : I.Nontrivial
  bad : Set E
  bad_sub : bad ⊆ I
  bad_countable : bad.Countable
  Sct : Type
  carrier : Sct → Set E
  sec_open : ∀ U, ∃ O, IsOpen O ∧ carrier U = I ∩ O
  IsStrip : Sct → Sct → Prop
  G : Set E → Set Sct
  𝒮 : Set (Set E)
  𝒮_sep : ∀ S ∈ 𝒮, IsSeparator I S
  /-- Lemma 4 (1). -/
  𝒮_cofinal : ∀ R, IsSeparator I R → ∃ S ∈ 𝒮, S ⊆ R
  two_disjoint : ∃ S T, IsSeparator I S ∧ IsSeparator I T ∧ Disjoint S T
  /-- Lemma 1. -/
  lemma1 : ∀ S, IsSeparator I S → ∀ 𝒦 : Set (Set E), 𝒦.Countable →
    (∀ K ∈ 𝒦, (∃ p ∈ I, K = composant I p) ∨ Shrinks carrier G S K) → ∃ x ∈ S, ∀ K ∈ 𝒦, x ∉ K
  /-- Lemma 3. -/
  lemma3 : ∀ A B : Set E, A ⊆ I → B ⊆ I → Disjoint A B →
    (∀ p, ¬ ((composant I p ∩ A).Nonempty ∧ (composant I p ∩ B).Nonempty)) →
    (A ∪ B).Countable → (B \ bad).Nonempty →
    (∀ W, (carrier W ∩ B).Nonempty → ∃ X S, IsStrip X W ∧ IsSeparator I S ∧ Disjoint S A ∧
      X ∈ G S ∧ ∀ U ∈ G S, (carrier U ∩ B).Nonempty) →
    ∃ T, IsSeparator I T ∧ Disjoint T A ∧
      ∀ S, IsSeparator I S → Disjoint S B → Shrinks carrier G S T
  /-- The claim proved in Case 2(ii) of §3 (from Lemmas 2 and 4 and the geometry of sections). -/
  lemma5 : ∀ (A B : Set E) (W : Sct), B ⊆ I → (carrier W ∩ B).Nonempty →
    (∀ X S, IsStrip X W → IsSeparator I S → Disjoint S A → X ∈ G S →
      ∃ U ∈ G S, Disjoint (carrier U) B) →
    ∀ S ∈ 𝒮, Disjoint S A → Shrinks carrier G S (carrier W ∩ closure B)

/-! ### Composant facts in an indecomposable continuum -/

section Comp

variable {K : Set E}

theorem mem_of_mem_composant {p q : E} (h : q ∈ composant K p) : p ∈ K := by
  obtain ⟨C, ⟨-, hpC, hCK, -⟩, -⟩ := h
  exact hCK hpC

theorem composant_eq_of_mem (hK : IsIndecomposable K) (hnt : K.Nontrivial) {p q : E}
    (h : q ∈ composant K p) : composant K q = composant K p :=
  hK.composant_eq_of_inter ⟨q, mem_composant_self hnt (composant_subset h), h⟩

theorem mem_composant_comm (hK : IsIndecomposable K) (hnt : K.Nontrivial) {p q : E}
    (h : q ∈ composant K p) : p ∈ composant K q := by
  rw [composant_eq_of_mem hK hnt h]
  exact mem_composant_self hnt (mem_of_mem_composant h)

end Comp

namespace RudinContinuum

variable (R : RudinContinuum E)

/-- Rudin's `𝔅`: countable subsets of `I` with at most one point on any composant. -/
def 𝔅 : Set (Set E) :=
  {B | B.Countable ∧ B ⊆ R.I ∧ ∀ p ∈ B, ∀ q ∈ B, q ∈ composant R.I p → q = p}

/-- The data `(A_α, Z_α, 𝒦_α)` of Rudin's induction. -/
structure St (E : Type) where
  A : Set E
  Z : Set E
  𝒦 : Set (Set E)

/-- Rudin's induction hypotheses H1–H5 (with `A ⊆ I` and `bad ⊆ Z` added for convenience;
the monotonicity part of H1 is `Mono`). -/
structure Inv (s : St E) : Prop where
  sub : s.A ⊆ R.I
  h1 : Disjoint s.A s.Z
  h2 : ∀ p ∈ s.A, composant R.I p \ {p} ⊆ s.Z
  h3 : s.A.Countable
  h4c : s.𝒦.Countable
  h4 : s.Z ⊆ ⋃₀ s.𝒦
  bad : R.bad ⊆ s.Z
  h5 : ∀ S ∈ R.𝒮, ∀ K ∈ s.𝒦,
    (S ∩ s.A).Nonempty ∨ (∃ p ∈ R.I, K = composant R.I p) ∨ Shrinks R.carrier R.G S K

/-- Monotonicity of the induction data. -/
structure Mono (s s' : St E) : Prop where
  A : s.A ⊆ s'.A
  Z : s.Z ⊆ s'.Z
  𝒦 : s.𝒦 ⊆ s'.𝒦

theorem Mono.refl (s : St E) : Mono s s := ⟨subset_rfl, subset_rfl, subset_rfl⟩

theorem Mono.trans {s s' s'' : St E} (h : Mono s s') (h' : Mono s' s'') : Mono s s'' :=
  ⟨h.A.trans h'.A, h.Z.trans h'.Z, h.𝒦.trans h'.𝒦⟩

/-- The targets enumerated by the CH function `f`. -/
abbrev Tgt := {B // B ∈ R.𝔅} ⊕ {S // S ∈ R.𝒮}

/-- What a step must achieve for the target `t` (used in §4). -/
def Handled : R.Tgt → St E → St E → Prop
  | Sum.inr S, _, s' => (S.1 ∩ s'.A).Nonempty
  | Sum.inl B, s, s' => (B.1 \ s.Z).Nonempty →
      (∃ T, IsSeparator R.I T ∧ T \ B.1 ⊆ s'.Z) ∨
      (∃ W, (R.carrier W ∩ (B.1 \ s.Z)).Nonempty ∧
        (R.carrier W ∩ closure (B.1 \ s.Z)) \ s.A ⊆ s'.Z)

/-- The initial data: `A = ∅`, `Z` and `𝒦` the composants of the bad points. -/
def init : St E :=
  ⟨∅, ⋃ p ∈ R.bad, composant R.I p, (fun p => composant R.I p) '' R.bad⟩

theorem inv_init : R.Inv R.init where
  sub := empty_subset _
  h1 := Set.empty_disjoint _
  h2 := fun _ h => absurd h (notMem_empty _)
  h3 := countable_empty
  h4c := R.bad_countable.image _
  h4 := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 hx
    exact ⟨_, ⟨p, hp, rfl⟩, hx⟩
  bad := fun p hp => mem_iUnion₂.2 ⟨p, hp, mem_composant_self R.nontrivial (R.bad_sub hp)⟩
  h5 := by
    rintro S - K ⟨p, hp, rfl⟩
    exact Or.inr (Or.inl ⟨p, R.bad_sub hp, rfl⟩)

variable {R}

/-- If `a ∈ A`, `x ∉ Z` and `a` lies on the composant of `x`, then `a = x` (from H2). -/
theorem Inv.eq_of_mem_composant {s : St E} (hs : R.Inv s) {a x : E} (ha : a ∈ s.A)
    (hx : x ∉ s.Z) (hax : a ∈ composant R.I x) : a = x := by
  by_contra hne
  exact hx (hs.h2 a ha ⟨mem_composant_comm R.indec R.nontrivial hax, Ne.symm hne⟩)

/-- **One step of Rudin's induction** (Cases 1, 2(i), 2(ii) of §3). -/
theorem exists_good {s : St E} (hs : R.Inv s) (t : R.Tgt) :
    ∃ s', R.Inv s' ∧ Mono s s' ∧ R.Handled t s s' := by
  rcases t with ⟨B, hBc, hBI, hB1⟩ | ⟨S, hS⟩
  · -- Case 2
    set Bs := B \ s.Z with hBs
    set As := s.A \ B with hAs
    by_cases hne : Bs.Nonempty
    swap
    · exact ⟨s, hs, Mono.refl s, fun h => absurd h hne⟩
    have hBsI : Bs ⊆ R.I := sdiff_subset.trans hBI
    by_cases hi : ∀ W, (R.carrier W ∩ Bs).Nonempty → ∃ X S, R.IsStrip X W ∧
        IsSeparator R.I S ∧ Disjoint S As ∧ X ∈ R.G S ∧ ∀ U ∈ R.G S, (R.carrier U ∩ Bs).Nonempty
    · -- Case 2(i)
      have hcomp : ∀ p, ¬ ((composant R.I p ∩ As).Nonempty ∧
          (composant R.I p ∩ Bs).Nonempty) := by
        rintro p ⟨⟨a, hap, haA, haB⟩, ⟨b, hbp, hbB, hbZ⟩⟩
        have hab : a ∈ composant R.I b := by
          rw [composant_eq_of_mem R.indec R.nontrivial hbp]; exact hap
        exact haB (hs.eq_of_mem_composant haA hbZ hab ▸ hbB)
      obtain ⟨T, hT, hTA, hTS⟩ := R.lemma3 As Bs (sdiff_subset.trans hs.sub) hBsI
        (disjoint_left.2 fun x hxA hxB => hxA.2 hxB.1) hcomp
        ((hs.h3.mono sdiff_subset).union (hBc.mono sdiff_subset))
        (by obtain ⟨b, hb⟩ := hne; exact ⟨b, hb, fun h => hb.2 (hs.bad h)⟩) hi
      refine ⟨⟨s.A ∪ Bs, s.Z ∪ (⋃ p ∈ Bs, composant R.I p \ {p}) ∪ (T \ Bs),
        s.𝒦 ∪ ((fun p => composant R.I p) '' Bs) ∪ {T}⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        ⟨subset_union_left, subset_union_left.trans subset_union_left,
          subset_union_left.trans subset_union_left⟩,
        fun _ => Or.inl ⟨T, hT, fun x hx => Or.inr ⟨hx.1, fun h => hx.2 h.1⟩⟩⟩
      · exact union_subset hs.sub hBsI
      · rw [disjoint_left]
        rintro y (hyA | hyB) hyZ
        · rcases hyZ with (hyZ | hyU) | hyT
          · exact disjoint_left.1 hs.h1 hyA hyZ
          · obtain ⟨p, hp, hyp, hyne⟩ := mem_iUnion₂.1 hyU
            exact hyne (hs.eq_of_mem_composant hyA hp.2 hyp)
          · by_cases hyBB : y ∈ B
            · exact hyT.2 ⟨hyBB, disjoint_left.1 hs.h1 hyA⟩
            · exact disjoint_left.1 hTA hyT.1 ⟨hyA, hyBB⟩
        · rcases hyZ with (hyZ | hyU) | hyT
          · exact hyB.2 hyZ
          · obtain ⟨p, hp, hyp, hyne⟩ := mem_iUnion₂.1 hyU
            exact hyne (hB1 p hp.1 y hyB.1 hyp)
          · exact hyT.2 hyB
      · rintro p (hpA | hpB)
        · exact (hs.h2 p hpA).trans (subset_union_left.trans subset_union_left)
        · exact fun x hx => Or.inl (Or.inr (mem_iUnion₂.2 ⟨p, hpB, hx⟩))
      · exact hs.h3.union (hBc.mono sdiff_subset)
      · exact (hs.h4c.union ((hBc.mono sdiff_subset).image _)).union (countable_singleton _)
      · rintro x ((hxZ | hxU) | hxT)
        · obtain ⟨K, hK, hxK⟩ := hs.h4 hxZ
          exact ⟨K, Or.inl (Or.inl hK), hxK⟩
        · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxU
          exact ⟨_, Or.inl (Or.inr ⟨p, hp, rfl⟩), hxp.1⟩
        · exact ⟨T, Or.inr rfl, hxT.1⟩
      · exact hs.bad.trans (subset_union_left.trans subset_union_left)
      · rintro S' hS' K ((hK | ⟨p, hp, rfl⟩) | rfl)
        · rcases hs.h5 S' hS' K hK with h | h
          · exact Or.inl (h.mono (inter_subset_inter_right _ subset_union_left))
          · exact Or.inr h
        · exact Or.inr (Or.inl ⟨p, hBsI hp, rfl⟩)
        · by_cases hSA : (S' ∩ (s.A ∪ Bs)).Nonempty
          · exact Or.inl hSA
          · refine Or.inr (Or.inr (hTS S' (R.𝒮_sep S' hS') ?_))
            rw [disjoint_left]
            exact fun x hxS hxB => hSA ⟨x, hxS, Or.inr hxB⟩
    · -- Case 2(ii)
      push Not at hi
      obtain ⟨W, hWB, hWno⟩ := hi
      have hhyp : ∀ X S, R.IsStrip X W → IsSeparator R.I S → Disjoint S As → X ∈ R.G S →
          ∃ U ∈ R.G S, Disjoint (R.carrier U) Bs := by
        intro X S hX hS hSA hXG
        obtain ⟨U, hU, hUB⟩ := hWno X S hX hS hSA hXG
        exact ⟨U, hU, disjoint_iff_inter_eq_empty.2 hUB⟩
      refine ⟨⟨s.A, s.Z ∪ ((R.carrier W ∩ closure Bs) \ s.A), s.𝒦 ∪ {R.carrier W ∩ closure Bs}⟩,
        ⟨hs.sub, ?_, fun p hp => (hs.h2 p hp).trans subset_union_left, hs.h3,
          hs.h4c.union (countable_singleton _), ?_, hs.bad.trans subset_union_left, ?_⟩,
        ⟨subset_rfl, subset_union_left, subset_union_left⟩,
        fun _ => Or.inr ⟨W, hWB, subset_union_right⟩⟩
      · rw [disjoint_union_right]
        exact ⟨hs.h1, disjoint_sdiff_right⟩
      · rintro x (hxZ | hxW)
        · obtain ⟨K, hK, hxK⟩ := hs.h4 hxZ
          exact ⟨K, Or.inl hK, hxK⟩
        · exact ⟨_, Or.inr rfl, hxW.1⟩
      · rintro S' hS' K (hK | rfl)
        · exact hs.h5 S' hS' K hK
        · by_cases hSA : (S' ∩ s.A).Nonempty
          · exact Or.inl hSA
          · refine Or.inr (Or.inr (R.lemma5 As Bs W hBsI hWB hhyp S' hS' ?_))
            rw [disjoint_left]
            exact fun x hxS hxA => hSA ⟨x, hxS, hxA.1⟩
  · -- Case 1
    by_cases hSA : (S ∩ s.A).Nonempty
    · exact ⟨s, hs, Mono.refl s, hSA⟩
    obtain ⟨x, hxS, hxK⟩ := R.lemma1 S (R.𝒮_sep S hS) s.𝒦 hs.h4c fun K hK =>
      (hs.h5 S hS K hK).resolve_left hSA
    have hxZ : x ∉ s.Z := fun h => by
      obtain ⟨K, hK, hxK'⟩ := hs.h4 h
      exact hxK K hK hxK'
    have hxI : x ∈ R.I := (R.𝒮_sep S hS).2.1 hxS
    refine ⟨⟨s.A ∪ {x}, s.Z ∪ (composant R.I x \ {x}), s.𝒦 ∪ {composant R.I x}⟩,
      ⟨union_subset hs.sub (singleton_subset_iff.2 hxI), ?_, ?_, hs.h3.union (countable_singleton _),
        hs.h4c.union (countable_singleton _), ?_, hs.bad.trans subset_union_left, ?_⟩,
      ⟨subset_union_left, subset_union_left, subset_union_left⟩,
      ⟨x, hxS, Or.inr rfl⟩⟩
    · rw [disjoint_left]
      rintro y (hyA | rfl) (hyZ | hyC)
      · exact disjoint_left.1 hs.h1 hyA hyZ
      · exact hyC.2 (hs.eq_of_mem_composant hyA hxZ hyC.1)
      · exact hxZ hyZ
      · exact hyC.2 rfl
    · rintro p (hpA | rfl)
      · exact (hs.h2 p hpA).trans subset_union_left
      · exact subset_union_right
    · rintro y (hyZ | hyC)
      · obtain ⟨K, hK, hyK⟩ := hs.h4 hyZ
        exact ⟨K, Or.inl hK, hyK⟩
      · exact ⟨_, Or.inr rfl, hyC.1⟩
    · rintro S' hS' K (hK | rfl)
      · rcases hs.h5 S' hS' K hK with h | h
        · exact Or.inl (h.mono (inter_subset_inter_right _ subset_union_left))
        · exact Or.inr h
      · exact Or.inr (Or.inl ⟨x, hxI, rfl⟩)

end RudinContinuum

end Erdos910.Rudin
