import Rudin.Continuum.Indec
import Rudin.Separators

/-!
# Lemma 4 of Rudin's paper

Every separating set `R` of `I` contains a separating set `S` such that `I \ S` is the union of
two mutually separated sets `D` and `F`, each of which meets every section that meets `S`.

Rudin's proof only uses that there are countably many sections and that each is open relative
to `I`. Start from a splitting `I \ R = D₀ ∪ F₀` and go through the sections one at a time: a
section that misses `D` is added to `F`, a section that meets `D` but misses `F` is added to `D`.
At the end, put `S = I \ (D ∪ F)`. This is done here for any countable family of relatively open
subsets of a closed set (`exists_sub_separator`).
-/

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

variable {E : Type} [MetricSpace E]

namespace Lemma4

/-- `X` is open relative to `I`. -/
def RelOpen (I X : Set E) : Prop := ∃ O, IsOpen O ∧ X = I ∩ O

theorem RelOpen.subset {I X : Set E} (h : RelOpen I X) : X ⊆ I := by
  obtain ⟨O, -, rfl⟩ := h; exact inter_subset_left

theorem RelOpen.union {I X Y : Set E} (hX : RelOpen I X) (hY : RelOpen I Y) :
    RelOpen I (X ∪ Y) := by
  obtain ⟨O, hO, rfl⟩ := hX
  obtain ⟨O', hO', rfl⟩ := hY
  exact ⟨O ∪ O', hO.union hO', (inter_union_distrib_left _ _ _).symm⟩

theorem RelOpen.iUnion {I : Set E} {X : ℕ → Set E} (hX : ∀ n, RelOpen I (X n)) :
    RelOpen I (⋃ n, X n) := by
  choose O hO hXO using hX
  refine ⟨⋃ n, O n, isOpen_iUnion hO, ?_⟩
  rw [inter_iUnion]
  exact iUnion_congr hXO

/-- A set inside `I` disjoint from a relatively open set has closure disjoint from it. -/
theorem RelOpen.disjoint_closure {I X Y : Set E} (hX : RelOpen I X) (hY : Y ⊆ I)
    (hd : Disjoint Y X) : Disjoint (closure Y) X := by
  obtain ⟨O, hO, rfl⟩ := hX
  have : Disjoint Y O := by
    rw [disjoint_left] at hd ⊢
    exact fun y hy hyO => hd hy ⟨hY hy, hyO⟩
  exact (this.closure_left hO).mono_right inter_subset_right

variable {ι : Type*} (c : ι → Set E)

open Classical in
/-- One step: deal with one more member of the family. -/
def step (p : Set E × Set E) : Option ι → Set E × Set E
  | none => p
  | some i =>
    if (c i ∩ p.1).Nonempty then (if (c i ∩ p.2).Nonempty then p else (p.1 ∪ c i, p.2))
    else (p.1, p.2 ∪ c i)

/-- The sequence of pairs. -/
def seq (p₀ : Set E × Set E) (e : ℕ → Option ι) : ℕ → Set E × Set E
  | 0 => p₀
  | n + 1 => step c (seq p₀ e n) (e n)

/-- Two disjoint relatively open sets. -/
def Inv (I : Set E) (p : Set E × Set E) : Prop :=
  RelOpen I p.1 ∧ RelOpen I p.2 ∧ Disjoint p.1 p.2

variable {c}

theorem step_inv {I : Set E} (hc : ∀ i, RelOpen I (c i)) {p : Set E × Set E} (hp : Inv I p)
    (o : Option ι) : Inv I (step c p o) := by
  obtain ⟨h1, h2, h3⟩ := hp
  cases o with
  | none => exact ⟨h1, h2, h3⟩
  | some i =>
    simp only [step]
    split_ifs with hD hF
    · exact ⟨h1, h2, h3⟩
    · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hF
      exact ⟨h1.union (hc i), h2, disjoint_union_left.2 ⟨h3, hF⟩⟩
    · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hD
      exact ⟨h1, h2.union (hc i), disjoint_union_right.2 ⟨h3, hD.symm⟩⟩

omit [MetricSpace E] in
theorem step_mono (p : Set E × Set E) (o : Option ι) :
    p.1 ⊆ (step c p o).1 ∧ p.2 ⊆ (step c p o).2 := by
  cases o with
  | none => exact ⟨subset_rfl, subset_rfl⟩
  | some i =>
    simp only [step]
    split_ifs
    · exact ⟨subset_rfl, subset_rfl⟩
    · exact ⟨subset_union_left, subset_rfl⟩
    · exact ⟨subset_rfl, subset_union_left⟩

end Lemma4

open Lemma4 in
/-- **Lemma 4**, abstractly: for a countable family of relatively open subsets of a closed set
`I`, every separating set `R` of `I` contains a separating set `S` such that `I \ S` is the union
of two mutually separated sets, each meeting every member of the family that meets `S`. -/
theorem exists_sub_separator {I : Set E} (hI : IsClosed I) {ι : Type*} [Countable ι]
    (c : ι → Set E) (hc : ∀ i, ∃ O, IsOpen O ∧ c i = I ∩ O) {R : Set E}
    (hR : IsSeparator I R) :
    ∃ S ⊆ R, IsSeparator I S ∧ ∃ D F : Set E, I \ S = D ∪ F ∧ Disjoint (closure D) F ∧
      Disjoint D (closure F) ∧ ∀ i, (c i ∩ S).Nonempty → (D ∩ c i).Nonempty ∧ (F ∩ c i).Nonempty := by
  obtain ⟨hRc, hRI, U, V, hU, hV, hUV, hcov, hu, hv⟩ := hR
  obtain ⟨e, he⟩ := exists_surjective_nat (Option ι)
  have hc' : ∀ i, RelOpen I (c i) := hc
  set p₀ : Set E × Set E := ((I \ R) ∩ U, (I \ R) ∩ V)
  have h₀ : Inv I p₀ := by
    refine ⟨⟨Rᶜ ∩ U, hRc.isOpen_compl.inter hU, ?_⟩, ⟨Rᶜ ∩ V, hRc.isOpen_compl.inter hV, ?_⟩, ?_⟩
    · ext x; simp [p₀, and_assoc]
    · ext x; simp [p₀, and_assoc]
    · exact (hUV.mono inter_subset_right inter_subset_right)
  have hinv : ∀ n, Inv I (seq c p₀ e n) := by
    intro n
    induction n with
    | zero => exact h₀
    | succ n ih => exact step_inv hc' ih (e n)
  have hmono₁ : Monotone fun n => (seq c p₀ e n).1 :=
    monotone_nat_of_le_succ fun n => (step_mono (seq c p₀ e n) (e n)).1
  have hmono₂ : Monotone fun n => (seq c p₀ e n).2 :=
    monotone_nat_of_le_succ fun n => (step_mono (seq c p₀ e n) (e n)).2
  set D := ⋃ n, (seq c p₀ e n).1
  set F := ⋃ n, (seq c p₀ e n).2
  have hD : RelOpen I D := RelOpen.iUnion fun n => (hinv n).1
  have hF : RelOpen I F := RelOpen.iUnion fun n => (hinv n).2.1
  have hDF : Disjoint D F := by
    rw [disjoint_iUnion_left]; intro m
    rw [disjoint_iUnion_right]; intro n
    exact (hinv (max m n)).2.2.mono (hmono₁ (le_max_left m n)) (hmono₂ (le_max_right m n))
  have hD₀ : p₀.1 ⊆ D := subset_iUnion (fun n => (seq c p₀ e n).1) 0
  have hF₀ : p₀.2 ⊆ F := subset_iUnion (fun n => (seq c p₀ e n).2) 0
  set S := I \ (D ∪ F)
  have hIS : I \ S = D ∪ F := by
    rw [sdiff_sdiff_cancel_left (union_subset hD.subset hF.subset)]
  refine ⟨S, ?_, ?_, D, F, hIS, hF.disjoint_closure hD.subset hDF, ?_, ?_⟩
  · intro x ⟨hxI, hx⟩
    by_contra hxR
    rcases hcov ⟨hxI, hxR⟩ with h | h
    · exact hx (Or.inl (hD₀ ⟨⟨hxI, hxR⟩, h⟩))
    · exact hx (Or.inr (hF₀ ⟨⟨hxI, hxR⟩, h⟩))
  · rw [isSeparator_iff]
    obtain ⟨OD, hOD, hDe⟩ := hD
    obtain ⟨OF, hOF, hFe⟩ := hF
    refine ⟨?_, sdiff_subset, ?_⟩
    · have : S = I ∩ (OD ∪ OF)ᶜ := by
        ext x
        simp only [S, hDe, hFe, mem_sdiff, mem_union, mem_inter_iff, mem_compl_iff]
        tauto
      rw [this]
      exact hI.inter (hOD.union hOF).isClosed_compl
    · rw [hIS]
      intro hpc
      obtain ⟨x, hx, hxD, hxF⟩ := hpc OD OF hOD hOF
        (union_subset (hDe ▸ inter_subset_right |>.trans subset_union_left)
          (hFe ▸ inter_subset_right |>.trans subset_union_right))
        (by
          obtain ⟨y, hy⟩ := hu
          exact ⟨y, Or.inl (hD₀ ⟨hy.1, hy.2⟩), (hDe ▸ hD₀ ⟨hy.1, hy.2⟩ : y ∈ I ∩ OD).2⟩)
        (by
          obtain ⟨y, hy⟩ := hv
          exact ⟨y, Or.inr (hF₀ ⟨hy.1, hy.2⟩), (hFe ▸ hF₀ ⟨hy.1, hy.2⟩ : y ∈ I ∩ OF).2⟩)
      have hxI : x ∈ I := by
        rcases hx with h | h
        · exact (hDe ▸ h : x ∈ I ∩ OD).1
        · exact (hFe ▸ h : x ∈ I ∩ OF).1
      exact hDF.le_bot ⟨(hDe ▸ ⟨hxI, hxD⟩ : x ∈ D), (hFe ▸ ⟨hxI, hxF⟩ : x ∈ F)⟩
  · exact hD.disjoint_closure hF.subset hDF.symm |>.symm
  · intro i ⟨x, hxc, hxS⟩
    obtain ⟨n, hn⟩ := he (some i)
    have hstep : seq c p₀ e (n + 1) = step c (seq c p₀ e n) (some i) := by
      rw [Lemma4.seq, hn]
    have h1 : (seq c p₀ e (n + 1)).1 ⊆ D := subset_iUnion (fun n => (seq c p₀ e n).1) (n + 1)
    have h2 : (seq c p₀ e (n + 1)).2 ⊆ F := subset_iUnion (fun n => (seq c p₀ e n).2) (n + 1)
    have hD' : (seq c p₀ e n).1 ⊆ D := subset_iUnion (fun n => (seq c p₀ e n).1) n
    have hF' : (seq c p₀ e n).2 ⊆ F := subset_iUnion (fun n => (seq c p₀ e n).2) n
    simp only [step] at hstep
    split_ifs at hstep with hA hB
    · obtain ⟨y, hy⟩ := hA
      obtain ⟨z, hz⟩ := hB
      exact ⟨⟨y, hD' hy.2, hy.1⟩, ⟨z, hF' hz.2, hz.1⟩⟩
    · exfalso
      have : c i ⊆ D := fun y hy => h1 (by rw [hstep]; exact Or.inr hy)
      exact hxS.2 (Or.inl (this hxc))
    · exfalso
      have : c i ⊆ F := fun y hy => h2 (by rw [hstep]; exact Or.inr hy)
      exact hxS.2 (Or.inr (this hxc))

namespace RudinSeq

variable (Q : RudinSeq E)

instance : Countable (Section Q) := by
  refine Function.Injective.countable (f := fun U : Section Q => (U.k, U.i, U.j)) ?_
  intro U V h
  cases U
  cases V
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

theorem isClosed_I : IsClosed Q.I :=
  isClosed_iInter fun n => (Q.Γ n).isCompact_star.isClosed

/-- **Lemma 4.** There is a collection `𝒮` of separating sets such that every separating set
contains a member of `𝒮`, and every member of `𝒮` has property (2) of Lemma 4. -/
theorem lemma4 : ∃ 𝒮 : Set (Set E), (∀ S ∈ 𝒮, IsSeparator Q.I S) ∧
    (∀ R, IsSeparator Q.I R → ∃ S ∈ 𝒮, S ⊆ R) ∧ (∀ S ∈ 𝒮, Q.Lemma4Prop S) := by
  refine ⟨{S | IsSeparator Q.I S ∧ Q.Lemma4Prop S}, fun S hS => hS.1, fun R hR => ?_,
    fun S hS => hS.2⟩
  obtain ⟨S, hSR, hS, D, F, h1, h2, h3, h4⟩ := exists_sub_separator Q.isClosed_I
    (Section.carrier (Q := Q)) (fun U => ⟨interior U.links, isOpen_interior, rfl⟩) hR
  exact ⟨S, ⟨hS, D, F, h1, h2, h3, h4⟩, hSR⟩

end RudinSeq

end

end Erdos910.Rudin
