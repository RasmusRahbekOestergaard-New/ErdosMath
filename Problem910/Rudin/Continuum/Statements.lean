import Rudin.Continuum.Subcontinua

/-!
# Rudin's continuum `I`: the statements of §1–2

This file was the to-do list of the formalisation: every result of §1–2 of Rudin's paper that is
used later, stated in Lean with `sorry`. All of them are now proved, and the file only records
where each proof is.

The proofs are about the concrete sequence `rudinSeq` built in `Existence.lean`, not about an
arbitrary sequence with properties (1)–(5). Rudin's §1.4–1.5 read the structure of `I` off the
picture. The concrete chains come with coordinates, in which that structure can be computed.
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

/-! **1.5 (b)** (`composant_inter_section`) is proved in `Subcontinua.lean`, in the form that
Lemma 1 uses: the intersection of a composant and a section lies in the union of countably many
components of the section. The paper's further statement that every proper nondegenerate
subcontinuum of `I` is an arc is not needed and is not formalised. -/

/-! **1.5 (c), second part** (`mem_G_of_isBlock`) is proved in `BlockG.lean`. -/

/-! Two disjoint separating sets (`exists_disjoint_separators`) are built in `Separation.lean`. -/

/-! ### §2: the preparatory lemmas

Lemmas 1 and 2 are proved in `Prep.lean` from the statements above, and Lemma 4 in
`Lemma4.lean`. -/

/-! **Lemma 3** (`lemma3_proof`) is proved in `Lemma3.lean`. -/

/-! **Case 2(ii)** (`case2ii_proof`) is proved in `Case2ii.lean`. -/

end Plane

end Erdos910.Rudin
