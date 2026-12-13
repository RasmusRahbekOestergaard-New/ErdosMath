# Erdős Problem 910(i) — working notes

**Question (i).** Let X ⊆ ℝⁿ be connected with at least two points. Must X contain a
connected subset Y with at least two points and Y not homeomorphic to X?

Call such a Y a *witness*. Call X a *counterexample* if it has no witness, so that every
connected subset of X with at least two points is homeomorphic to X.

## Status

* erdosproblems.com marks #910 as answered "no" by Rudin [Ru58], assuming CH.
  Rudin's paper was published in Fund. Math. 46 (1958); it was not rejected.
* The formal-conjectures repository (`FormalConjectures/ErdosProblems/910.lean`)
  states both parts strictly and marks them **open**:
  - Rudin's set M has the property that M \ N is countable for every connected N ⊆ M
    with at least two points. Nobody has shown that every such N is homeomorphic to M,
    so M is not known to be a counterexample to (i).
  - A result that needs CH cannot disprove the statement in ZFC.
* Two recent Zenodo preprints claim partial results for plane sets under extra
  hypotheses on their projection fibres. They are not peer-reviewed and not yet checked.

## ZFC reductions: what a counterexample must look like

Throughout, X ⊆ ℝⁿ is connected and has at least two points. B(p,r) is the open ball,
B̄(p,r) the closed ball and S(p,r) the sphere.

### Lemma 1 (bumping to the sphere)
Let p ∈ X and r > 0. Suppose N := X ∩ B̄(p,r) is compact and some point of X lies at
distance ≥ r from p. Then the connected component C of p in N meets S(p,r).

*Proof.* N is compact Hausdorff, so components of N equal quasi-components. If C missed
the compact set N ∩ S(p,r), compactness would give a set A that is clopen in N, contains p
and misses S(p,r). Then A ⊆ B(p,r):
* A is open in X, because it is open in N ∩ B(p,r), which is open in X.
* A is closed in X, because it is closed in N, which is compact and hence closed.
* A is not all of X, because the point at distance ≥ r is not in A.

That contradicts the connectedness of X. ∎

### Lemma 2 (X contains a nondegenerate continuum and is not compact)
If X is not compact and contains a compact connected set K with at least two points,
then K is a witness, since compactness is a topological invariant. ∎

### Lemma 3 (X is compact)
If X is compact, X has a witness that is not compact.

*Proof.* Pick p ∈ X and 0 < r < max_{x∈X} |x − p|. Let K be the component of p in the
open set U = X ∩ B(p,r). For every s < r, Lemma 1 applied with radius s gives a connected
set that contains p, meets S(p,s) and lies in U. That set is contained in K. So
sup_{x∈K} |x − p| = r, but this supremum is not attained, because K ⊆ B(p,r). Hence K is
not compact. Also K ∋ p has at least two points. ∎

### Lemma 4 (X is locally compact at some point)
If X is locally compact at some point p, then X has a witness.

*Proof.* Take r > 0 with X ∩ B̄(p,r) compact. If X ⊆ B(p,r), then X = X ∩ B̄(p,r) is
compact, and Lemma 3 applies. Otherwise Lemma 1 gives a continuum through p that meets
S(p,r), so it has at least two points. Lemma 3 (if X is compact) or Lemma 2 (if not)
finishes. ∎

### Corollary (shape of a counterexample)
A counterexample X, if one exists, is:
1. not compact;
2. **punctiform**: it contains no compact connected set with more than one point;
3. **nowhere locally compact**;
4. of cardinality 𝔠;
5. homeomorphic to each of its nondegenerate connected subsets. So every
   homeomorphism-invariant property of X is inherited by those subsets.

In particular n ≥ 2, and the case n = 1 is settled: every connected subset of ℝ with
at least two points is an interval, so it is compact or contains a compact subinterval.

### Observation 5 (dispersion points are hereditary)
Suppose X has a dispersion point p, meaning X \ {p} is totally disconnected. Then every
connected Y ⊆ X with at least two points contains p and has p as its dispersion point.
A connected set has at most one dispersion point, so any homeomorphism Y → X sends p to p
and restricts to Y \ {p} ≅ X \ {p}.

So sets with a dispersion point, such as Knaster–Kuratowski fan variants, are natural
candidates. For such an X, (i) reduces to a question about totally disconnected spaces:

> Is there a connected set X with dispersion point p such that, for every connected
> Y ∋ p in X, Y \ {p} ≅ X \ {p}?

## Program B (CH construction)

The goal is a counterexample under CH. Rudin's set M already gives property (★):
every connected N ⊆ M with at least two points is M \ C for some countable C.
To finish, one would have to arrange in addition:

(★★) M \ C ≅ M for every countable C ⊆ M with M \ C connected.

The idea is to interleave Rudin's transfinite induction of length ω₁ = 𝔠 with a
bookkeeping of the 𝔠 many countable sets C. For each C, build a homeomorphism
h_C : M → M \ C as a limit of homeomorphisms between Gδ supersets, using Lavrentiev
extension. This is the standard technique for CH constructions of homogeneous or rigid
sets. The hard part is keeping (★) true while adding the points that the maps h_C need.

A simpler route to try first is to look for an X whose subsets X \ C are all homeomorphic
to X. Examples would be X \ C ≅ X for all countable C, or the dispersion-point reduction
of Observation 5. Then combine that X with a Rudin-type "connected subsets are
co-countable" property.

## Lean plan

* Formalise Lemmas 1–4 and the corollary. This settles erdos_910.parts.i for n ≤ 1 and
  for every X that is compact, locally compact somewhere, or contains a nondegenerate
  continuum.
* Mathlib has `connectedComponent_eq_iInter_isClopen` (components equal
  quasi-components in compact Hausdorff spaces), which is the key input for Lemma 1.

## Project A: formalising Rudin's theorem (`erdos_910.variants.rudin_CH`)

### Facts any such M must satisfy (proved informally, ZFC)
* M is **widely connected**: every connected N ⊆ M with ≥ 2 points is dense in M.
  (A nonempty open subset of a connected metric space with ≥ 2 points has size 𝔠,
  so co-countable subsets are dense.)
* M has **no cut points**. If M \ {x} = A ⊔ B (separated), then A ∪ {x} is connected
  and its complement B is uncountable, which contradicts Rudin's property.
* Hence cl M is an **indecomposable continuum** (the closure of a widely connected set
  is indecomposable). So any formal proof needs an indecomposable plane continuum.
  Rudin builds one as ⋂ₙ Γₙ* for chains Γₙ of 2-cells with mesh < 1/n.
* Separator criterion (formalised: `Rudin/Separators.lean`): for N dense in a closed
  set K, N is connected iff N meets every separator of K. In an indecomposable K, every
  separator meets every composant.

### Formal pieces done
* `Rudin/Separators.lean`: `IsSeparator`, and `isPreconnected_iff_forall_separator`
  (compiles, no `sorry`).
* `Rudin/Bumping.lean`: boundary bumping (general sublevel-set form and ball form).
* `Rudin/Continua.lean`: `IsContinuum`, `composant`, `IsIndecomposable`. Composants are
  connected and dense; in an indecomposable continuum they are equal or disjoint; every
  separator meets every composant; if M meets each composant in a countable set, then
  every nontrivial connected N ⊆ M is dense in K.
* `Rudin/Indecomposable.lean`: proper subcontinua of an indecomposable continuum are
  nowhere dense.
* `Rudin/Composants.lean`: (Baire) a nondegenerate indecomposable continuum is not a
  countable union of composants. Hence every separator has a point outside any countably
  many given composants.

All compile with `lake build` in /home/user/erdos910, with no `sorry`.

* `Rudin/Interface.lean`: the structure `RudinContinuum`. It records exactly what §3–4 of
  Rudin's paper use from §1–2: sections, strips, G(S), the family 𝒮, and Lemmas 1, 3 and 4,
  plus the claim proved inside Case 2(ii) (`lemma5`). It also proves one induction step:
  Cases 1, 2(i) and 2(ii) preserve H1–H5 (`exists_good`).
* `Rudin/Construction.lean`: the transfinite recursion over ω₁ (limit stages are unions),
  the CH enumeration of 𝔅 ⊕ 𝒮, and §4: M is connected and nontrivial, and M \ N is
  countable for every nontrivial connected N ⊆ M (`exists_rudin_set`).
* `Rudin/Main.lean`: `rudin_CH_of_rudinContinuum`. A `RudinContinuum` in ℝ² implies the exact
  formal-conjectures statement `erdos_910.variants.rudin_CH`. Axioms used: propext,
  Classical.choice, Quot.sound only.

### Done: the chains (§1.2)
* `Rudin/Continuum/Fold.lean`: an open partial homeomorphism `fold k c` of ℝ × ℝ on the
  half-plane y < c. It is the identity on x ≤ k, bends the strip k ≤ x ≤ k+1 into a half annulus
  around (k, c) (polar coordinates), and is the half-turn (x, y) ↦ (2k+1-x, 2c-y) on x ≥ k+1.
  The inverse is given explicitly using `polarCoord`.
* `Rudin/Continuum/Chains.lean`: a chain is presented as φ(standard strip), with φ continuous
  and injective on [0, L] × [0, 1] and open on the open strip (`Emb`). Then the links φ([i, i+1] ×
  [0, 1]) form a chain of 2-cells (`toChain`). One step is the map M = (affine) ∘ fold with
  N ≥ 6 lane squares per link. Lane 1 runs at height [1/N, 2/N] from link m to the last link.
  The fold is a half annulus inside the last link. Lane 2 runs at height [4/N, 5/N] back to
  link 0. All of properties (2)–(4) reduce to explicit boxes (`exists_stepData`). Property (4)
  only needs that the fold link is not inside link l, i.e. l is not the last link.
* `Rudin/Continuum/Existence.lean`: stages are chosen by recursion. Uniform continuity of φₙ
  gives the mesh bound. The points a, b, c are defined afterwards: each is a point of a nested
  sequence of designated links (first, middle or last), with roles rotating mod 3. Result:
  `exists_rudinSeq` (no sorry).

### Done: 1.3 (`Rudin/Continuum/Indec.lean`)
* Each Γₙ* is compact and connected, and the Γₙ* decrease. A decreasing sequence of compact
  connected sets has a connected intersection (`isPreconnected_iInter_of_antitone`, proved here
  since Mathlib lacks it). So I is a continuum.
* A connected subset of Γ* that meets links i and j meets every link between them.
* Two of a, b, c lie in the end links of Γₙ, and which two rotates with n mod 3. So a closed
  connected subset of I containing two of them meets every link of Γₙ for arbitrarily large n,
  hence is I (mesh → 0).
* If I = A ∪ B, then by pigeonhole A or B contains two of a, b, c. So I is indecomposable.
  The points are distinct because each pair lies in the two disjoint end links at some level.
  So I is nontrivial.

### Done: specialise to the concrete sequence, and two disjoint separators
* `Existence.lean` now defines the sequence explicitly (`Chains.seqOf`, `rudinSeq`), with
  `Plane.Q := rudinSeq` and `Plane.stage n`, the stage whose chain is `Γ n`. The remaining
  statements in `Statements.lean` are about `Plane.Q`. The reason: from properties (1)–(5)
  alone, the section structure of 1.4–1.5 would need plane topology (Schoenflies-type
  theorems). The concrete chains have coordinates in which every fold sits in a link containing
  a, b or c. Elsewhere each step is affine, so in coordinates I ∩ section should be
  interval × (compact set of heights).
* Only `lemma1`, `lemma3`, `lemma4`, `case2ii` and `exists_disjoint_separators` are used by
  `Assembly.lean`. The other statements are stepping stones and can be replaced.
* `Separation.lean`: in the coordinates of Γ₀ the cut {x₀} × [0, 1] with 1 < x₀ < L - 1 splits
  the strip. I has a and c in the two end links, so I ∩ cut separates I. Two cuts at
  x₀ = 5/4 and 7/4 are disjoint (`exists_disjoint_separators`).

### Done: the product structure of sections (1.4)
* `Chains.IsStep` records the formula of each step map (`stepMap N (mN+1) ((L-1-m)N)`, N ≥ 6),
  and `Stage.Next` now carries it.
* `Product.lean`. The *runs* of a stage are x ∈ [1, m] and x ∈ [m+1, L-1], away from the bad
  links 0, m, L-1. Over a run the next stage is two lanes, heights [1/N, 2/N] (outgoing, only
  over the right run) and [4/N, 5/N] (returning). Each lane is an affine copy of a run of the
  next stage (`StepNum.decode`, `encode₁/₂`, `run₁/₂`); the fold lies over the last link.
* `approx s d` is stage s+d in the coordinates of stage s, `Islice s = ⋂ d approx s d`, and
  `Plane.I_eq`: I = φ(Islice). By induction on d: over a run, `approx` looks the same over every
  vertical line (`approx_indep`), and its vertical intervals have length ≤ 6⁻ᵈ
  (`approx_noInterval`).
* `Plane.section_prod`: for a section U of Γₖ on links i … j, there is H ⊆ (0, 1) compact,
  nonempty, totally disconnected, with I ∩ (Lᵢ ∪ … ∪ Lⱼ) = φ([i, j+1] × H) and
  U = φ((i, j+1) × H). The edges x = i, j+1 are not in the interior of the links because φ is
  injective on the whole strip (`Emb.not_mem_interior_image`).
* This replaces the old statement `section_homeomorph` (closure U ≅ Cantor × [0, 1]), which
  nothing used. With `heights U` named, also closure U = φ([i, j+1] × H), and the ends are
  φ({i} × H) and φ({j+1} × H) (`end₀_eq`, `end₁_eq`).

### Done: Lemma 4, and Lemmas 1–2 from facts about sections
* `Sections.lean`: strips are reflexive/transitive; closure U \ U = ends; for U ∈ G(S),
  S ∩ closure U = S ∩ U, and S meets U (`G_inter_nonempty`, via the product structure: otherwise
  the splitting of U would split H into two relatively clopen parts, and the left end forces all
  of H into one of them).
* `Lemma4.lean`: Lemma 4, fully proved. Rudin's proof only uses that sections are countably many
  and open in I; it is done for any countable family of relatively open sets
  (`exists_sub_separator`).
* `Prep.lean`: Lemma 1 and Lemma 2, proved from 1.5 (a)–(d) and two facts that Rudin uses
  without comment, now stated in `Statements.lean`:
  `exists_strip_disjoint_component` (every section has a strip missing a given arc-segment
  component of another section) and `exists_strip_forall_meets` (if two sections meet, the
  first has a strip all of whose strips meet the second).
* Lemma 2 is now stated as `ShrinksAway S K`, i.e. without the closure of K in the conclusion.
  That is what Lemma 3 and Case 2(ii) use, and the proof then needs no "without loss of
  generality" step.
* The remaining facts about sections (1.5 (a)–(d) and the two above) all come from one picture:
  over a run of stage s, every later stage is a union of affine copies of runs, with full height
  pieces. A "chart" lemma making that precise should give them.

### Done: the chart lemma, and the two facts used in Lemmas 1–2
* `Chart.lean` (generic, any starting stage). `comp s d` is the composite of the step maps
  from stage s + d down to stage s, so φ_{s+d} = φ_s ∘ comp s d, and comp maps I (in stage
  s + d coordinates) onto I (in stage s coordinates). For [a, b] inside a run of stage s,
  `pieces s a b d` is an explicit list: each piece is a block [c, e] of whole links of stage
  s + d inside a run, on which comp is (x, y) ↦ (α ± x/P, β ± y/P) with P ≥ 6ᵈ
  (`isPiece_of_mem`), and every point of stage s + d over [a, b] lies in a piece
  (`exists_piece`). A piece over the right run has two children (the two lanes of the next step),
  one over the left run has one child, which lies over the right run; the two lanes have disjoint
  sets of heights. Hence below every piece there is one whose heights miss any given finite set
  (`exists_avoid`).
* `Strips.lean` (plane). Each piece of the chart of a section U gives a section of stage
  U.k + d (`pieceSection`), which is a strip of U and equals (i, j + 1) × (H ∩ J) in U's
  coordinates. S1 (`subset_of_isStrip`): a connected subset of X meeting a strip X' lies in X'
  (X' is open in I and its frontier lies in the ends of X, which miss X). A connected subset of
  a section lies in one horizontal arc (`subset_arc`), since H is totally disconnected. An arc
  of W meets U in finitely many horizontal arcs of U (`exists_finite_heights`, by the chart lemma
  for whichever of U, W is coarser).
* `exists_strip_forall_meets`: take a piece section around a common point with heights so
  small that every horizontal arc passes near that point, hence through W; by S1 every strip
  contains a whole arc. `exists_strip_disjoint_component`: take a piece section avoiding the
  finitely many heights at which the component meets U. Both fully proved; Lemma 1 and Lemma 2
  now rest only on 1.5 (a)–(d).
* `StripG.lean`: 1.5 (c), first part (`strip_mem_G`), fully proved and without the hypothesis
  that S separates I. By S1 a strip V of U is a union of whole arcs of U, and each arc has one
  endpoint in each end of V (`strip_arc`). The arcs whose left endpoint is in the left end of V
  form V⁺, the others V⁻; both are open in I (their sets of heights are closed and complementary
  in the heights of V, which are open in the heights of U). A splitting U \ S = A ∪ B gives the
  splitting (A ∩ V⁺ ∪ B ∩ V⁻) ∪ (B ∩ V⁺ ∪ A ∩ V⁻) of V \ S; near an end point of V, the points
  of U lie in V⁺ (or V⁻), which gives the closure conditions.
* Lemma 2 no longer assumes that S is a separating set (the proof never used it).

### Done: 1.5 (a) and (d); Lemma 2 is fully proved
* `DisjointStrips.lean`, 1.5 (d). Compare U and V in the chart of the coarser one, at the depth
  of the finer one: distinct pieces have disjoint sets of heights (`J_eq_of_inter`), and in a
  piece the heights of U and V correspond by the affine height map. If U is coarser, V itself
  works; otherwise the strips are the piece sections of V. If Z is a strip of U all of whose
  strips meet Y and p ∈ Z ∩ Vₘ is not in Y, a strip of Z with heights close to p's
  (`exists_strip_near`) can meet Vₘ only in p's piece, at heights close to p's, hence not in Y.
  Strips of V are unions of arcs of V over a closed set of heights (`strip_heights`).
* `GNonempty.lean`, 1.5 (a). Each special point lies in the interior of the first, middle or
  last link, hence in no other link (`eq_of_mem_interior_link`), so every block of links in the
  right run of a chain is a section (`mkSection`). Given the separation I \ S ⊆ O₁ ∪ O₂ and
  points p, q on the two sides, take a stage whose links are small. The returning lane of the
  next stage runs back over the whole of that stage, so its right run has a link inside a link
  through p and a link inside a link through q. The links strictly between them form a section
  with one end near p and the other near q, which is in G(S) (`mem_G_of_ends`).
* With these, Lemma 2 is fully proved, and Lemma 1 rests only on 1.5 (b)
  (`composant_inter_section`).

### Done: 1.5 (c), second part
* `BlockG.lean` (`mem_G_of_isBlock`). Let U \ S = A ∪ B split U, with U a block of V. S is
  closed and misses the ends of U, so S misses the parts of U within ε of its ends. There each
  horizontal segment is connected and lies in A or in B; a segment in B near the left end would,
  by continuity of φ, force nearby segments into B too, contradicting that the left end lies in
  the closure of A (`side_subset`). So the part of U near its left end lies in A and the part
  near its right end lies in B. Then A ∪ (V left of i + ε) and B ∪ (V right of j + 1 − ε) split
  V \ (S ∩ U). Fully proved (no `sorry`); it does not use that S separates I.

### Done: Lemma 3
Rudin's families Fₙ of sections, with Y(U), P(U), Q(U), are replaced by *boxes* in the
coordinates of one section U with property λ: a box is (a, b) × C with i < a < b < j + 1 and
C ⊆ H open in H. `GB S β` is G(S) for boxes, and property λ for boxes (`Lam`) asks for a
separating set S missing A with β ∈ GB(S) and every section of G(S) meeting B.
* `Boxes.lean`: `resolve` (Rudin's Y(U)). Given a box in GB(S) and a point q ∉ S over it, a
  smaller box in GB(S) over a closed and open neighbourhood of the height of q, avoiding a given
  finite set of heights, whose x-range misses q.
* `BlockSec.lean`: `exists_block`. Blocks of links of a piece of the chart of U are sections;
  in the coordinates of U they are (u, v) × g(H') with ends over u and v, and u, v can be put
  near any two given positions.
* `L3Tools.lean`:
  * `exists_B_point` (density). In a box with property λ, a long block with ends in the two end
    zones of the box lies in G(S), so it meets B.
  * `exists_pbox` (Rudin's P(U)). Hypothesis (2), applied to a small block around a point of B,
    gives a strip X with property λ. Its heights split into two closed classes by which end of X
    each arc meets on the left (`strip_arc`), and one class gives a box with property λ.
* `L3Root.lean`: the root box (i + r, j + 1 − r) × H of a section U ∈ G(S);
  `exists_section_mem` (every point of I other than a, b, c lies in a section: the links have
  small diameter); points of a section at the same height lie in one composant.
* `L3Step.lean`, `Lemma3.lean`: the construction. A state is a set of leaves (boxes with
  property λ whose heights partition H) and finitely many chosen points of B, one for each
  rational interval Ω_m of heights. The even steps treat the points of A: the leaf over the
  height of a point of A is split by `resolve`, so the new leaf lies to one side of the point.
  The chosen heights are avoided, which is possible because a height with a point of A carries
  no point of B (they would lie in one composant). The odd steps treat pairs (m, k): a point
  of B over Ω_m is chosen once and for all, and a box of size < 1/(k + 1) next to it is split
  off with `exists_pbox`. D is the part of I left of the leaves of all stages; it is open in I,
  and T = closure D \ D. Over the heights of a leaf (a, b) × C, T lies in [a, b] × C. So T misses
  A, and every strip of U has a strip on which T stays within 1/(k + 1) of a chosen point of B;
  that gives the hypothesis of Lemma 2. Fully proved (no `sorry`).

### Done: Case 2(ii)
Rudin's argument (p. 23–24) has two gaps. It says "Q ⊂ U since the ends of Q are in U", which
does not follow. It also applies 2(ii)(b) to S ∩ Q, which needs S ∩ Q to be a separating set.
The proof in `Case2ii.lean` goes as follows. Fix U ∈ G(S) and let I \ S = D ∪ F be the
splitting of Lemma 4.
* If every strip of W has a strip missing S ∩ U ∩ closure B, then Lemma 2 gives V.
* Otherwise some strip X of W has all its strips meeting S ∩ U.
  * `cross_or_arc`: if a point of S ∩ U lies on an arc of a section Y, then either a
    horizontal segment of Y inside U joins a point of D to a point of F, or the whole arc lies
    in S. The proof follows the arc until it leaves S inside U (`exit_point`). It then puts a
    small block around the starting point: the block meets S, so by Lemma 4 it meets both D
    and F.
  * Applied in W: otherwise every arc of X is in S (density of good heights, `exists_strip_near`),
    so X ⊆ S, while X meets D.
  * `block_cross`: a block P of a piece strip Z of W across the segment lies in U, with one end
    in D and the other in F. So P ∈ G(S) (`mem_G_of_ends`), and S ∩ P separates I
    (`isSeparator_inter`, using the part of I left of P and the part right of P).
    `mem_G_of_isBlock` gives Z ∈ G(S ∩ P), and the hypothesis on W gives J ∈ G(S ∩ P) missing B.
  * J meets S ∩ P ⊆ U. The arc of J through such a point is not inside S: its end is in S
    but not in P (S ∩ P misses the ends of J), and `exit_point` would give a point of P \ S on
    it. So `cross_or_arc` gives a segment of J inside U from D to F. A block V across it is in
    G(S), lies in U ∩ J, and so misses closure B.

The interface field `lemma5` now also assumes B ⊆ I. That holds where it is used, and the
claim needs it: without it, points of B outside I could accumulate on V.

### Done: 1.5 (b) (`Subcontinua.lean`)
Proved form (what Lemma 1 uses): for a section U, composant(I, p) ∩ U ⊆ ⋃₀ 𝒞 with 𝒞 a countable
set of components of U. The arc statement of the paper is not formalised (unused).

* Composants are countable unions of pieces `closure (cc (I \ ball q r) p)`, each closed,
  preconnected and missing q ∈ I, so a proper subcontinuum (`composant_subset_iUnion_piece`).
* For a proper X: find stage t, interval [c, e] over one run and height y with
  [c, e] × {y} ⊆ Islice and every point of X ∩ W on it. Then `exists_countable_cover`: a segment
  g [c, e] ⊆ I meets W = I ∩ interior(links) in the components of images of rational points.
* `split_pre`: Xₜ (X in stage t coordinates) cannot be split by two closed sets, since X is
  connected and φₜ is injective and continuous on the compact rectangle.
* No special point in X: for large t, X misses links 0, m, L − 1, so Xₜ is over one run; a
  height between two heights of Xₜ with no point of Islice (`Islice_noInterval`, `Islice_indep`)
  would split it.
* pt r ∈ X, pt (r + 1) ∉ X: at t ≡ r (mod 3), pt r is in link 0 and pt (r + 1) in link m, so
  Xₜ is left of link m (P0). Unfolding three steps with `StepNum.decode` (lanes forced by P0 at
  t and t + 3), a point over the left run comes from one over the left run of stage t + 3 with
  height y ↦ N₃(5 − N₂(5 − N₁ y)) − 1, slope ≥ 216. Induction: heights differ by ≤ 216⁻ᵈ.
  For large t ≡ r, link 0 misses closure W, so X ∩ W is over the left run.
* pt r and pt (r + 2) in X: at t ≡ r they are in links 0 and L − 1; the link of a point of
  I \ X splits Xₜ. So X = I.

With this, `rudin_CH` has no `sorry`: `#print axioms` gives [propext, Classical.choice,
Quot.sound].

### Check against formal-conjectures
The official `erdos_910.variants.rudin_CH` is universe-polymorphic (`ℵ₁ = 𝔠` in `Cardinal.{u_1}`).
The first version of `rudin_CH` fixed `Cardinal.{0}`, and `exact` failed on the verbatim
statement. Fixed by `ch_zero_of_ch` (`Cardinal.lift_injective`, simp with `lift_aleph`,
`lift_continuum`). `Check/Official.lean` now proves the verbatim statement; the `pp.all` forms of
the two statements are identical; same Mathlib commit.
