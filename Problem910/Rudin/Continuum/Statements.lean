import Rudin.Continuum.Separation

/-!
# Rudin's continuum `I`: the statements of §1–2

Every result of §1–2 of Rudin's paper that is used later, stated in Lean. The proofs are still
`sorry`: this file is the to-do list for the rest of the formalisation.

The statements are about the concrete sequence `rudinSeq` built in `Existence.lean`, not about
an arbitrary sequence with properties (1)–(5). Rudin's §1.4–1.5 read the structure of `I` off the
picture. The concrete chains come with coordinates, in which that structure can be computed.

Proved results are moved out of this file as they are completed. Only `lemma1`, `lemma3`,
`lemma4` and `case2ii` (and `exists_disjoint_separators`, proved in `Separation.lean`) are used
directly in `Assembly.lean`. The
others are intermediate steps and may be replaced by more convenient statements.
-/

open Set Metric Topology

namespace Erdos910.Rudin

/-! The existence of the chains (§1.2) is proved in `Existence.lean`. -/

namespace Plane

open RudinSeq (Section)

/-! §1.3 (`isIndecomposable_I`, `nontrivial_I`) is proved in `Indec.lean`. -/

/-! ### §1.4 -/

/-- **1.4 (b).** The closure of a section is homeomorphic to `Cantor set × [0,1]`, with the
section corresponding to `0 < y < 1` and its two ends to `y = 0` and `y = 1`. -/
theorem section_homeomorph (U : Section Q) :
    ∃ h : closure U.carrier ≃ₜ {p : ℝ × ℝ // p.1 ∈ cantorSet ∧ p.2 ∈ Icc (0 : ℝ) 1},
      ∀ x : closure U.carrier,
        ((x : E) ∈ U.carrier ↔ (h x : ℝ × ℝ).2 ∈ Ioo (0 : ℝ) 1) ∧
        ((x : E) ∈ U.end₀ ↔ (h x : ℝ × ℝ).2 = 0) ∧
        ((x : E) ∈ U.end₁ ↔ (h x : ℝ × ℝ).2 = 1) := by
  sorry

/-! ### §1.5 -/

/-- **1.5 (a).** If `S` is a separating set, then `G(S)` is not empty. -/
theorem G_nonempty {S : Set E} (hS : IsSeparator Q.I S) : (Q.G S).Nonempty := by
  sorry

/-- From the proof of **1.5 (b)**: every proper nondegenerate subcontinuum of `I` is an arc. -/
theorem isArc_of_proper_subcontinuum {X : Set E} (hX : IsContinuum X) (hXI : X ⊆ Q.I)
    (hne : X ≠ Q.I) (hnt : X.Nontrivial) : IsArc X := by
  sorry

/-- **1.5 (b).** The intersection of a composant and a section is the union of countably many
of the arc segments which are the components of the section. -/
theorem composant_inter_section {p : E} (hp : p ∈ Q.I) (U : Section Q) :
    ∃ 𝒞 : Set (Set E), 𝒞.Countable ∧
      (∀ J ∈ 𝒞, IsArcSegment J ∧ ∃ x ∈ U.carrier, J = connectedComponentIn U.carrier x) ∧
      composant Q.I p ∩ U.carrier = ⋃₀ 𝒞 := by
  sorry

/-- **1.5 (c), first part.** Strips of a member of `G(S)` belong to `G(S)`. -/
theorem strip_mem_G {S : Set E} (hS : IsSeparator Q.I S) {U V : Section Q} (hU : U ∈ Q.G S)
    (hV : V.IsStrip U) : V ∈ Q.G S := by
  sorry

/-- **1.5 (c), second part.** If `U ∈ G(S)` is a block of `V`, then `V ∈ G(S ∩ U)`. -/
theorem mem_G_of_isBlock {S : Set E} (hS : IsSeparator Q.I S) {U V : Section Q}
    (hU : U ∈ Q.G S) (hUV : U.IsBlock V) : V ∈ Q.G (S ∩ U.carrier) := by
  sorry

/-- **1.5 (d).** For sections `U` and `V`, `V` has disjoint strips `V₁, …, Vₙ` covering
`U ∩ V`, such that: if `Y` is a strip of `Vₘ`, `Z` is a strip of `U`, and every strip of `Z`
meets `Y`, then `Z ∩ Vₘ = Z ∩ Y`. -/
theorem exists_disjoint_strips (U V : Section Q) :
    ∃ (n : ℕ) (W : Fin n → Section Q), (∀ m, (W m).IsStrip V) ∧
      Pairwise (fun m m' => Disjoint (W m).carrier (W m').carrier) ∧
      U.carrier ∩ V.carrier ⊆ ⋃ m, (W m).carrier ∧
      ∀ m (Y Z : Section Q), Y.IsStrip (W m) → Z.IsStrip U →
        (∀ Z' : Section Q, Z'.IsStrip Z → (Z'.carrier ∩ Y.carrier).Nonempty) →
        Z.carrier ∩ (W m).carrier = Z.carrier ∩ Y.carrier := by
  sorry

/-! Two disjoint separating sets (`exists_disjoint_separators`) are built in `Separation.lean`. -/

/-! ### §2: the preparatory lemmas -/

/-- **Lemma 1.** -/
theorem lemma1 {S : Set E} (hS : IsSeparator Q.I S) {𝒦 : Set (Set E)} (h𝒦 : 𝒦.Countable)
    (hK : ∀ K ∈ 𝒦, (∃ p ∈ Q.I, K = composant Q.I p) ∨ Q.ShrinksAway S K) :
    ∃ x ∈ S, ∀ K ∈ 𝒦, x ∉ K := by
  sorry

/-- **Lemma 2.** -/
theorem lemma2 {S K : Set E} (hS : IsSeparator Q.I S) {V : Section Q} (hKV : K ⊆ V.carrier)
    (hstrip : ∀ X : Section Q, X.IsStrip V →
      ∃ Y : Section Q, Y.IsStrip X ∧ Y.carrier ∩ K ∩ S = ∅) :
    ∀ U ∈ Q.G S, ∃ W ∈ Q.G S, W.carrier ⊆ U.carrier ∧ W.carrier ∩ closure K ∩ S = ∅ := by
  sorry

/-- **Lemma 3.** -/
theorem lemma3 {A B : Set E} (hA : A ⊆ Q.I) (hB : B ⊆ Q.I) (hAB : Disjoint A B)
    (hcomp : ∀ p, ¬ ((composant Q.I p ∩ A).Nonempty ∧ (composant Q.I p ∩ B).Nonempty))
    (hc : (A ∪ B).Countable) (hbad : (B \ Q.bad).Nonempty)
    (h2 : ∀ W : Section Q, (W.carrier ∩ B).Nonempty → ∃ (X : Section Q) (S : Set E),
      X.IsStrip W ∧ IsSeparator Q.I S ∧ Disjoint S A ∧ X ∈ Q.G S ∧
      ∀ U ∈ Q.G S, (U.carrier ∩ B).Nonempty) :
    ∃ T, IsSeparator Q.I T ∧ Disjoint T A ∧
      ∀ S, IsSeparator Q.I S → Disjoint S B →
        ∀ U ∈ Q.G S, ∃ V ∈ Q.G S, V.carrier ⊆ U.carrier ∧ V.carrier ∩ S ∩ T = ∅ := by
  sorry

/-- **Lemma 4.** -/
theorem lemma4 : ∃ 𝒮 : Set (Set E), (∀ S ∈ 𝒮, IsSeparator Q.I S) ∧
    (∀ R, IsSeparator Q.I R → ∃ S ∈ 𝒮, S ⊆ R) ∧ (∀ S ∈ 𝒮, Q.Lemma4Prop S) := by
  sorry

/-- **The claim of Case 2(ii) in §3** (proved there from Lemmas 2 and 4 and 1.5). -/
theorem case2ii {A B : Set E} (W : Section Q) (hWB : (W.carrier ∩ B).Nonempty)
    (hW : ∀ (X : Section Q) (S : Set E), X.IsStrip W → IsSeparator Q.I S → Disjoint S A →
      X ∈ Q.G S → ∃ U ∈ Q.G S, Disjoint U.carrier B)
    {S : Set E} (hS : IsSeparator Q.I S) (hS4 : Q.Lemma4Prop S) (hSA : Disjoint S A) :
    Q.ShrinksAway S (W.carrier ∩ closure B) := by
  sorry

end Plane

end Erdos910.Rudin
