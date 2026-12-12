# Erdős Problem 910: formalising Rudin's theorem

Erdős Problem 910 ([erdosproblems.com/910](https://www.erdosproblems.com/910)) asks whether every
connected set in ℝⁿ contains a nondegenerate connected subset not homeomorphic to it, and whether
(for n ≥ 2) every connected set has more than 2^ℵ₀ connected subsets. Erdős reported that
M. E. Rudin answered both in the negative under the continuum hypothesis:

> M. E. Rudin, *A connected subset of the plane*, Fund. Math. 46 (1958), 15–24.
> Assuming CH, there is a nondegenerate connected set M ⊆ ℝ² such that M \ N is countable for
> every nondegenerate connected N ⊆ M.

This folder formalises Rudin's theorem in Lean 4 + Mathlib. The target is
`erdos_910.variants.rudin_CH` from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

## Status

| File | Contents | Status |
|---|---|---|
| `Rudin/Separators.lean` | separating sets; a dense set is connected iff it meets every separating set | done |
| `Rudin/Bumping.lean` | boundary bumping | done |
| `Rudin/Continua.lean` | continua, composants, indecomposability; composants are dense and disjoint | done |
| `Rudin/Indecomposable.lean` | proper subcontinua of an indecomposable continuum are nowhere dense | done |
| `Rudin/Composants.lean` | (Baire) an indecomposable continuum is not a countable union of composants | done |
| `Rudin/Interface.lean` | `RudinContinuum`: what §3–4 of the paper use from §1–2; one induction step | done |
| `Rudin/Construction.lean` | the transfinite induction over ω₁ (§3) and the proof that M works (§4) | done |
| `Rudin/Main.lean` | a `RudinContinuum` in ℝ² implies `rudin_CH` | done |
| `Rudin/Continuum/Defs.lean` | §1: chains of 2-cells, Rudin's sequence, I, sections, ends, strips, blocks, G(S) | done |
| `Rudin/Continuum/Fold.lean` | the fold: an explicit homeomorphism bending a strip into a hairpin | done |
| `Rudin/Continuum/Chains.lean` | chains as images of a standard strip; one step Γₙ ↦ Γₙ₊₁ of the construction | done |
| `Rudin/Continuum/Existence.lean` | §1.2: Rudin's sequence of chains exists in ℝ² (`exists_rudinSeq`) | done |
| `Rudin/Continuum/Indec.lean` | §1.3: I is an indecomposable continuum, and it is nontrivial | done |
| `Rudin/Continuum/Separation.lean` | vertical cuts through Γ₀ are separating sets; two disjoint ones exist | done |
| `Rudin/Continuum/Product.lean` | §1.4: in coordinates, a section of I is (interval) × H and its ends are {i} × H and {j+1} × H, with H ⊆ (0, 1) compact, nonempty, totally disconnected | done |
| `Rudin/Continuum/Sections.lean` | strips; closure U \ U = ends; every U ∈ G(S) meets S | done |
| `Rudin/Continuum/Chart.lean` | the chart lemma: over a run of stage s, stage s + d is a finite union of affine pieces (whole links × [0, 1]) of height ≤ 6⁻ᵈ | done |
| `Rudin/Continuum/Strips.lean` | piece sections are strips; a connected set meeting a strip stays in it; components of sections lie in horizontal arcs; the two facts used in Lemmas 1–2 | done |
| `Rudin/Continuum/StripG.lean` | 1.5 (c), first part: strips of members of G(S) are in G(S) | done |
| `Rudin/Continuum/DisjointStrips.lean` | 1.5 (d): disjoint strips | done |
| `Rudin/Continuum/GNonempty.lean` | 1.5 (a): G(S) ≠ ∅ for a separating set S | done |
| `Rudin/Continuum/BlockG.lean` | 1.5 (c), second part: if U ∈ G(S) is a block of V, then V ∈ G(S ∩ U) | done |
| `Rudin/Continuum/Boxes.lean` | boxes (a, b) × C in the coordinates of a section; G(S) for boxes; `resolve`, the box form of Rudin's Y(U) | done |
| `Rudin/Continuum/BlockSec.lean` | blocks of piece sections: small sections with ends near two given positions | done |
| `Rudin/Continuum/L3Tools.lean` | density of B in boxes with property λ; small boxes with property λ next to a point of B (Rudin's P(U)) | done |
| `Rudin/Continuum/L3Root.lean` | the root box; every point of I other than a, b, c lies in a section; points at the same height lie in one composant | done |
| `Rudin/Continuum/L3Step.lean` | Lemma 3: the states of the construction and the A- and B-steps | done |
| `Rudin/Continuum/Lemma3.lean` | Lemma 3 (`lemma3_proof`) | done |
| `Rudin/Continuum/Lemma4.lean` | Lemma 4 | done |
| `Rudin/Continuum/Case2Tools.lean` | Case 2(ii): exit points of paths, crossings from D to F inside a section, blocks across a crossing, S ∩ V separates I | done |
| `Rudin/Continuum/Case2ii.lean` | the claim of Case 2(ii) (`case2ii_proof`) | done |
| `Rudin/Continuum/Subcontinua.lean` | 1.5 (b): a composant meets a section in countably many components of the section | done |
| `Rudin/Continuum/Statements.lean` | index of where each fact of §1–2 is proved (formerly the list of `sorry`s) | done |
| `Rudin/Continuum/Prep.lean` | Lemmas 1 and 2 | done |
| `Rudin/Continuum/Assembly.lean` | Rudin's continuum is a `RudinContinuum`; the final theorem `rudin_CH` | done |
| `Check/Official.lean` | the verbatim formal-conjectures statement, proved by `rudin_CH` | done |

`Erdos910.Rudin.rudin_CH` is the target statement, and it is **fully proved**: there is no
`sorry` left in the project, and

    #print axioms Erdos910.Rudin.rudin_CH
    -- [propext, Classical.choice, Quot.sound]

shows that it uses only the standard axioms of Lean and Mathlib. CH is a hypothesis of the
theorem (`ℵ₁ = 𝔠`), not an axiom.

### Checked against the official statement

`Check/Official.lean` copies `erdos_910.variants.rudin_CH` verbatim from
`FormalConjectures/ErdosProblems/910.lean` and proves it with `exact Erdos910.Rudin.rudin_CH`.
`lake build` builds it, and a `#guard_msgs` there fails the build if the axioms change. Further
checks:
* The fully elaborated statements (`set_option pp.all true`, universes included) of the official
  theorem, elaborated inside formal-conjectures, and of `Erdos910.Rudin.rudin_CH` are identical.
* Both projects use the same Mathlib commit (`0df444a`).
* The official statement is universe-polymorphic: CH is assumed in `Cardinal.{u}` for any `u`.
  `rudin_CH` has the same form and reduces to `Cardinal.{0}` with `Cardinal.lift`
  (`ch_zero_of_ch`).

The proof is about the concrete sequence `Erdos910.Rudin.rudinSeq` built in `Existence.lean`,
with its coordinates, not about an arbitrary sequence with properties (1)–(5). Rudin reads the
structure of sections off the picture. In coordinates it can be computed.

Two statements are slightly different from the paper. Both are the forms the later proofs use.
* 1.5 (b) is proved as an inclusion: a composant meets a section `U` inside countably many
  components of `U`. The paper's claim that proper subcontinua of `I` are arcs is not needed and
  is not formalised.
* Lemma 2 is stated without the closure of `K`, and the Case 2(ii) interface field assumes
  `B ⊆ I` (true where it is used).

### How the chains are built

Each chain Γₙ is the image of a standard strip `[0, L] × [0, 1]` under a map φₙ. The map is
continuous and injective on the strip and open on its interior, and the links of Γₙ are the images
of the unit squares `[i, i + 1] × [0, 1]`. To get Γₙ₊₁, precompose φₙ with a fixed map built from
the fold. In the coordinates of Γₙ, the new chain starts in the middle link, runs to the last link
in a lower lane, turns there in a half annulus, and runs back to the first link in an upper lane.
This turns type (x, y, z) into type (y, z, x), as Rudin's property (1) requires. The lanes are made
fine enough, by uniform continuity of φₙ, that the new links have diameter < 1/(n+1). The points
a, b, c are not fixed in advance. Each one is a point of a nested sequence of links, each inside
the interior of the one before.

## Building

```
lake exe cache get
lake build
```

`notes.md` has the mathematical notes and the plan.
