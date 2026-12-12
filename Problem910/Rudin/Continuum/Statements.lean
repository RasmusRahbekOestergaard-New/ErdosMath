import Rudin.Continuum.Sections

/-!
# Rudin's continuum `I`: the statements of §1–2

Every result of §1–2 of Rudin's paper that is used later, stated in Lean. The proofs are still
`sorry`: this file is the to-do list for the rest of the formalisation.

The statements are about the concrete sequence `rudinSeq` built in `Existence.lean`, not about
an arbitrary sequence with properties (1)–(5). Rudin's §1.4–1.5 read the structure of `I` off the
picture. The concrete chains come with coordinates, in which that structure can be computed.

Proved results are moved out of this file as they are completed. Of the two statements left,
`composant_inter_section` is used by Lemma 1 (`Prep.lean`); `isArc_of_proper_subcontinuum` is not
used.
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

/-! **1.5 (c), second part** (`mem_G_of_isBlock`) is proved in `BlockG.lean`. -/

/-! Two disjoint separating sets (`exists_disjoint_separators`) are built in `Separation.lean`. -/

/-! ### §2: the preparatory lemmas

Lemmas 1 and 2 are proved in `Prep.lean` from the statements above, and Lemma 4 in
`Lemma4.lean`. -/

/-! **Lemma 3** (`lemma3_proof`) is proved in `Lemma3.lean`. -/

/-! **Case 2(ii)** (`case2ii_proof`) is proved in `Case2ii.lean`. -/

end Plane

end Erdos910.Rudin
