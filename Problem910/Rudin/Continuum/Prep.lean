import Rudin.Continuum.Statements
import Rudin.Continuum.DisjointStrips
import Rudin.Continuum.GNonempty
import Rudin.Continuum.BlockG

/-!
# Lemmas 1 and 2 of Rudin's paper

Both are proved here from the facts about sections stated in `Statements.lean` (1.5 (a)–(d) and
two more facts that Rudin uses without comment) and from `Sections.lean`.

* **Lemma 1.** Fix `W ∈ G(S)`. Replace each composant in `𝒦` by the countably many arc
  segments that make up its intersection with `W`: these shrink away from `S`. Then shrink a
  sequence of sections `W = U₀ ⊇ U₁ ⊇ ⋯` in `G(S)`, one member of the new collection at a time. A
  point of `S ∩ ⋂ closure Uₙ` (nonempty by compactness) lies in no member of `𝒦`.
* **Lemma 2.** As in the paper: take the strips `V₁, …, Vₙ` of `V` given by 1.5 (d) for `U` and
  `V`, and shrink `U` to strips `W₁ ⊇ ⋯ ⊇ Wₙ` in `G(S)`, using `Vₘ` at step `m`. Compared with
  the paper, the conclusion is stated without the closure of `K`. That form is what Lemma 3 and
  Case 2(ii) use, and the proof needs no "without loss of generality" step.
-/

open Set Metric Topology

namespace Erdos910.Rudin

namespace Plane

open Chains
open RudinSeq (Section)
open RudinSeq.Section (IsStrip)

/-- **Lemma 1.** Let `S` be a separating set and `𝒦` a countable collection of sets, each of
which is a composant of `I` or shrinks away from `S`. Then some point of `S` lies in no member
of `𝒦`. -/
theorem lemma1 {S : Set E} (hS : IsSeparator Q.I S) {𝒦 : Set (Set E)} (h𝒦 : 𝒦.Countable)
    (hK : ∀ K ∈ 𝒦, (∃ p ∈ Q.I, K = composant Q.I p) ∨ Q.ShrinksAway S K) :
    ∃ x ∈ S, ∀ K ∈ 𝒦, x ∉ K := by
  obtain ⟨W, hW⟩ := G_nonempty hS
  -- the components of `W` shrink away from `S`
  have hcomp : ∀ x ∈ W.carrier, Q.ShrinksAway S (connectedComponentIn W.carrier x) := by
    intro x hx U hU
    obtain ⟨V, hVU, hVd⟩ := exists_strip_disjoint_component U W hx
    refine ⟨V, strip_mem_G hU hVU, hVU.1, ?_⟩
    rw [inter_assoc, hVd.inter_eq, inter_empty]
  -- a composant meets `W` in countably many such components
  have hC : ∀ K : Set E, ∃ 𝒞 : Set (Set E), 𝒞.Countable ∧ (∀ J ∈ 𝒞, Q.ShrinksAway S J) ∧
      ((∃ p ∈ Q.I, K = composant Q.I p) → K ∩ W.carrier ⊆ ⋃₀ 𝒞) := by
    intro K
    by_cases h : ∃ p ∈ Q.I, K = composant Q.I p
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨𝒞, hc, hJ, heq⟩ := composant_inter_section hp W
      refine ⟨𝒞, hc, fun J hJ𝒞 => ?_, fun _ => heq.subset⟩
      obtain ⟨-, x, hx, rfl⟩ := hJ J hJ𝒞
      exact hcomp x hx
    · exact ⟨∅, countable_empty, fun J hJ => absurd hJ (notMem_empty J), fun h' => absurd h' h⟩
  choose C hCc hCs hCcov using hC
  -- the new collection, all of whose members shrink away from `S`
  set 𝒦' : Set (Set E) := insert ∅ ({K ∈ 𝒦 | Q.ShrinksAway S K} ∪ ⋃ K ∈ 𝒦, C K) with h𝒦'
  have h𝒦'c : 𝒦'.Countable :=
    ((h𝒦.mono (sep_subset _ _)).union (h𝒦.biUnion fun K _ => hCc K)).insert ∅
  have h𝒦's : ∀ K ∈ 𝒦', Q.ShrinksAway S K := by
    rintro K (rfl | ⟨-, h⟩ | hK')
    · intro U hU; exact ⟨U, hU, subset_rfl, by rw [inter_empty]⟩
    · exact h
    · obtain ⟨K₀, -, hK₀⟩ := mem_iUnion₂.1 hK'; exact hCs K₀ K hK₀
  obtain ⟨f, hf⟩ := h𝒦'c.exists_eq_range ⟨∅, mem_insert _ _⟩
  have hfs : ∀ n, Q.ShrinksAway S (f n) := fun n => h𝒦's _ (hf ▸ mem_range_self n)
  -- the nested sequence of sections
  have : Nonempty (Section Q) := ⟨W⟩
  choose! next hnextG hnextsub hnextS using
    fun n (U : Section Q) (hU : U ∈ Q.G S) => hfs n U hU
  let u : ℕ → Section Q := fun n => Nat.rec W (fun n U => next n U) n
  have husucc : ∀ n, u (n + 1) = next n (u n) := fun n => rfl
  have huG : ∀ n, u n ∈ Q.G S := by
    intro n
    induction n with
    | zero => exact hW
    | succ n ih => rw [husucc]; exact hnextG n _ ih
  set t : ℕ → Set E := fun n => S ∩ closure (u n).carrier with ht
  have hne : (⋂ n, t n).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t (fun n => ?_)
      (fun n => ?_) ?_ (fun n => hS.1.inter isClosed_closure)
    · exact inter_subset_inter_right _
        (closure_mono (by rw [husucc]; exact hnextsub n _ (huG n)))
    · obtain ⟨x, hx⟩ := G_inter_nonempty (huG n)
      exact ⟨x, hx.1, subset_closure hx.2⟩
    · exact Q.isCompact_I.of_isClosed_subset (hS.1.inter isClosed_closure)
        (inter_subset_left.trans hS.2.1)
  obtain ⟨x, hx⟩ := hne
  have hxt : ∀ n, x ∈ S ∩ (u n).carrier := fun n => by
    rw [← inter_closure_eq (huG n)]; exact mem_iInter.1 hx n
  have hxf : ∀ n, x ∉ f n := by
    intro n hxn
    have h := hnextS n (u n) (huG n)
    rw [← husucc] at h
    have hm : x ∈ S ∩ (u (n + 1)).carrier ∩ f n := ⟨hxt (n + 1), hxn⟩
    rw [h] at hm
    exact hm
  refine ⟨x, (hxt 0).1, fun K hK𝒦 hxK => ?_⟩
  rcases hK K hK𝒦 with hc | hs
  · obtain ⟨J, hJ, hxJ⟩ := hCcov K hc ⟨hxK, (hxt 0).2⟩
    have : J ∈ 𝒦' := Or.inr (Or.inr (mem_iUnion₂.2 ⟨K, hK𝒦, hJ⟩))
    rw [hf] at this
    obtain ⟨n, rfl⟩ := this
    exact hxf n hxJ
  · have : K ∈ 𝒦' := Or.inr (Or.inl ⟨hK𝒦, hs⟩)
    rw [hf] at this
    obtain ⟨n, rfl⟩ := this
    exact hxf n hxK

/-- **Lemma 2.** Let `S` be a separating set and `K` a subset of a section `V` such that every
strip of `V` has a strip `Y` with `Y ∩ K ∩ S = ∅`. Then every `U ∈ G(S)` contains some
`W ∈ G(S)` with `S ∩ W ∩ K = ∅`. (The proof does not use that `S` separates `I`.) -/
theorem lemma2 {S K : Set E} {V : Section Q} (hKV : K ⊆ V.carrier)
    (hstrip : ∀ X : Section Q, X.IsStrip V →
      ∃ Y : Section Q, Y.IsStrip X ∧ Y.carrier ∩ K ∩ S = ∅) :
    Q.ShrinksAway S K := by
  intro U hU
  obtain ⟨n, Vs, hVs, -, hcov, hP⟩ := exists_disjoint_strips U V
  have key : ∀ t ≤ n, ∃ W : Section Q, W ∈ Q.G S ∧ W.IsStrip U ∧
      ∀ m : Fin n, (m : ℕ) < t → W.carrier ∩ (Vs m).carrier ∩ K ∩ S = ∅ := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨U, hU, IsStrip.refl U, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro ht
      obtain ⟨W, hWG, hWU, hW⟩ := ih (by omega)
      set m₀ : Fin n := ⟨t, by omega⟩ with hm₀
      have step : ∃ W' : Section Q, W' ∈ Q.G S ∧ W'.IsStrip W ∧
          W'.carrier ∩ (Vs m₀).carrier ∩ K ∩ S = ∅ := by
        by_cases hm : (W.carrier ∩ (Vs m₀).carrier).Nonempty
        · obtain ⟨X, hXV, hX⟩ := exists_strip_forall_meets (Vs m₀) W (by rwa [inter_comm])
          obtain ⟨Y, hYX, hY⟩ := hstrip X (hXV.trans (hVs m₀))
          obtain ⟨Z, hZW, hZ⟩ := exists_strip_forall_meets W Y (by
            obtain ⟨p, hp⟩ := hX Y hYX
            exact ⟨p, hp.2, hp.1⟩)
          refine ⟨Z, strip_mem_G hWG hZW, hZW, ?_⟩
          rw [hP m₀ Y Z (hYX.trans hXV) (hZW.trans hWU) hZ]
          exact subset_empty_iff.1 fun x hx => hY.subset ⟨⟨hx.1.1.2, hx.1.2⟩, hx.2⟩
        · refine ⟨W, hWG, IsStrip.refl W, ?_⟩
          rw [not_nonempty_iff_eq_empty.1 hm, empty_inter, empty_inter]
      obtain ⟨W', hW'G, hW'W, hW'⟩ := step
      refine ⟨W', hW'G, hW'W.trans hWU, fun m hm => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | hm
      · exact subset_empty_iff.1 fun x hx =>
          (hW m hm).subset ⟨⟨⟨hW'W.1 hx.1.1.1, hx.1.1.2⟩, hx.1.2⟩, hx.2⟩
      · have : m = m₀ := Fin.ext hm
        rw [this]
        exact hW'
  obtain ⟨W, hWG, hWU, hW⟩ := key n le_rfl
  refine ⟨W, hWG, hWU.1, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hxS, hxW⟩ hxK
  obtain ⟨m, hxm⟩ := mem_iUnion.1 (hcov ⟨hWU.1 hxW, hKV hxK⟩)
  have hx : x ∈ W.carrier ∩ (Vs m).carrier ∩ K ∩ S := ⟨⟨⟨hxW, hxm⟩, hxK⟩, hxS⟩
  rw [hW m m.2] at hx
  exact hx

end Plane

end Erdos910.Rudin
