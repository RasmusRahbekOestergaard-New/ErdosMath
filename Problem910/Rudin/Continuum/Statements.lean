import Rudin.Continuum.Sections

/-!
# Rudin's continuum `I`: the statements of §1–2

Every result of §1–2 of Rudin's paper that is used later, stated in Lean. The proofs are still
`sorry`: this file is the to-do list for the rest of the formalisation.

The statements are about the concrete sequence `rudinSeq` built in `Existence.lean`, not about
an arbitrary sequence with properties (1)–(5). Rudin's §1.4–1.5 read the structure of `I` off the
picture. The concrete chains come with coordinates, in which that structure can be computed.

Proved results are moved out of this file as they are completed. Of the statements here, only
`lemma3` and `case2ii` are used directly in `Assembly.lean`; the others are steps towards Lemmas
1–3 and Case 2(ii), and may be replaced by more convenient statements.
-/

open Set Metric Topology

namespace Erdos910.Rudin

/-! The existence of the chains (§1.2) is proved in `Existence.lean`. -/

namespace Plane

open RudinSeq (Section)

/-! §1.3 (`isIndecomposable_I`, `nontrivial_I`) is proved in `Indec.lean`. -/

/-! ### §1.4 -/

/-! 1.4 is proved in `Product.lean` (`section_prod`) in the form that the later steps use: in the
coordinates of the stage of `Γₖ`, a section is `(i, j + 1) × H` for a compact, nonempty, totally
disconnected `H ⊆ (0, 1)`. -/

/-! ### §1.5 -/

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

/-- **1.5 (c), second part.** If `U ∈ G(S)` is a block of `V`, then `V ∈ G(S ∩ U)`. -/
theorem mem_G_of_isBlock {S : Set E} (hS : IsSeparator Q.I S) {U V : Section Q}
    (hU : U ∈ Q.G S) (hUV : U.IsBlock V) : V ∈ Q.G (S ∩ U.carrier) := by
  sorry

/-! Two disjoint separating sets (`exists_disjoint_separators`) are built in `Separation.lean`. -/

/-! ### §2: the preparatory lemmas

Lemmas 1 and 2 are proved in `Prep.lean` from the statements above, and Lemma 4 in
`Lemma4.lean`. -/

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

/-- **The claim of Case 2(ii) in §3** (proved there from Lemmas 2 and 4 and 1.5). -/
theorem case2ii {A B : Set E} (W : Section Q) (hWB : (W.carrier ∩ B).Nonempty)
    (hW : ∀ (X : Section Q) (S : Set E), X.IsStrip W → IsSeparator Q.I S → Disjoint S A →
      X ∈ Q.G S → ∃ U ∈ Q.G S, Disjoint U.carrier B)
    {S : Set E} (hS : IsSeparator Q.I S) (hS4 : Q.Lemma4Prop S) (hSA : Disjoint S A) :
    Q.ShrinksAway S (W.carrier ∩ closure B) := by
  sorry

end Plane

end Erdos910.Rudin
