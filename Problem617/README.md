# Erdős Problem 617 in Lean: r = 6 complete, r = 8 and r = 9 up to computer-checked steps

Erdős Problem 617 ([erdosproblems.com/617](https://www.erdosproblems.com/617)), the Erdős–Gyárfás
balanced colouring problem: in every r-colouring of the edges of K_{r²+1}, are there r + 1 vertices
whose K_{r+1} misses some colour?

**Status (December 2026).**

| r | Who |
|---|---|
| 3, 4 | Erdős–Gyárfás (r = 3 also Chung–Liu 1978) |
| 5 | Xia–Szeider, arXiv 2610.24484 (Lean reduction plus checked SAT certificates); also Sneiderman |
| 6–9 | Sneiderman, July 2026, unrefereed ([github.com/Robby955/erdos-617-fixed-cases](https://github.com/Robby955/erdos-617-fixed-cases)) |
| general | open |

This folder is an exposition: a review of Sneiderman's r = 6 proof (`note.md`, no gap found), a
complete Lean formalisation of that proof, and a Lean proof of r = 8 in which one finite case
that Sneiderman settles by computer is an explicit hypothesis (see the r = 8 section below).
For r = 6: Two of its external inputs are replaced by direct proofs: the
Kang–Pikhurko equality lemma turns out to be unnecessary, and Brouwer's bound for 11 vertices is
proved here as `P_ge_58`. The degree-6 case of the 19-vertex lemma uses a different, shorter argument.

## What is proved in Lean

| Theorem | Statement |
|---|---|
| `Erdos617.statement_six` | `Statement 6`: every 6-colouring of the edges of K₃₇ has 7 vertices whose K₇ misses a colour |
| `Erdos617.brooksSix` | The case of Brooks's theorem used: a K₇-free graph on 37 vertices with maximum degree ≤ 6 has an independent 7-set |
| `Erdos617.T31` | On 31 vertices, if every 7-set spans ≤ 16 edges ("admissible") and the independence number is ≤ 5, there are ≥ 97 edges |
| `Erdos617.P3`, `Q19`, `P4`, `H25` | The clique lemmas for 18, 19, 24 and 25 vertices |
| `Erdos617.P_ge_58` | 11 vertices, α ≤ 2, no K₆ ⇒ ≥ 29 edges |

```
'Erdos617.statement_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos617.brooksSix' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There is no `sorry` and no `native_decide`. The one classical input, Brooks's theorem (not in
Mathlib), comes from Lovász's proof as formalised in
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
(`PaperLib/Combinatorics/SimpleGraph/Brooks.lean` and `Degeneracy.lean`, Apache License 2.0, see
`LICENSE-Brooks`). The parts needed are copied into `Erdos617/Brooks.lean` with one helper lemma
added for this Mathlib version (its helper lemmas are public here, so that they can be uploaded to
Prove2Me). The case used is stated as

```lean
def BrooksSix : Prop :=
  ∀ (G : SimpleGraph (Fin 37)) [DecidableRel G.Adj], G.CliqueFree 7 →
    (∀ v, G.degree v ≤ 6) → ∃ s : Finset (Fin 37), s.card = 7 ∧ G.IsIndepSet (s : Set (Fin 37))
```

and the conditional versions `erdos617_six_of_brooks` and `statement_six_of_brooks` are kept.

Edge counts are doubled throughout: `P G W` counts ordered adjacent pairs in W.

## r = 8: Lean proof with one finite hypothesis

| Theorem | Statement |
|---|---|
| `Erdos617.R8.statement_eight_of` | `H24d8 → Statement 8`: every 8-colouring of the edges of K₆₅ has 9 vertices whose K₉ misses a colour, given `H24d8` |
| `Erdos617.R8.floor23` | 23 vertices, α ≤ 3, no K₈, every 9-set ≤ 29 edges, density inherited from the other colours ⇒ ≥ 91 edges (no hypotheses) |
| `Erdos617.R8.floor24` | the same on 24 vertices ⇒ ≥ 106 edges, from `H24d8` |
| `Erdos617.R8.empty2`, `empty3`, `empty4` | no such set with α ≤ 2, 3, 4 has 16, 25, 36 vertices |

```
'Erdos617.R8.statement_eight_of' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The hypothesis is the minimum-degree-eight branch of Sneiderman's 24-vertex floor, which his
write-up reduces to 861 SAT instances refuted by checked LRAT proofs:

```lean
def H24d8 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V),
    W.card = 24 → AlphaLe G W 3 → ¬ HasK8 G W → Cap9 G W → (∀ x ∈ W, 8 ≤ dg G x W) →
    P G W ≤ 210 → False
```

Everything else is proved, and the proof differs from Sneiderman's in three places.

* **No Kang–Pikhurko theorem.** Sneiderman uses it for the degree window and twice in the
  23-vertex floor. Here the window is not needed, and `floor23` is proved by a direct argument on
  the 15 non-neighbours of a degree-7 vertex (`Erdos617/R8/Star.lean`, `Cover.lean`, `P23.lean`).
* **Fewer finite cases.** The other colours' Turán bound (`Dens`) is carried through the
  recursion. With it, minimum degree at most 7 in the 24-vertex floor (including Sneiderman's
  18-vertex LRAT endpoint at degree 5) is excluded by `empty2`, so only the degree-8 branch is
  assumed.
* **Recursion by table.** The floors for the residual sets after peeling eight-cliques are
  computed as tables (`Erdos617/R8/Table.lean`) whose step from one level to the next is checked
  by `decide` against a proved soundness lemma.

| File | Contents |
|---|---|
| `Erdos617/R8/Defs.lean` | the nine-set cap, `K₈` peeling, minimum-degree accounting |
| `Erdos617/R8/Table.lean` | floor tables and the checked recursion step |
| `Erdos617/R8/Floors.lean` | the family `Fam`, Turán density `Dens`, the floor tables for levels 1 to 7 |
| `Erdos617/R8/Star.lean` | the complement on 15 or 16 vertices: at most 50 edges, no 7-regular case |
| `Erdos617/R8/Ladder.lean` | `empty2`, `empty3`, `empty4` |
| `Erdos617/R8/Cover.lean` | the cover endgame for `floor23` |
| `Erdos617/R8/P23.lean` | `floor23` |
| `Erdos617/R8/Main.lean` | `H24d8`, `floor24`, Turán's bound, the peeling chain, Brooks for k = 8, `statement_eight_of` |

## r = 9: Lean proof with two finite hypotheses

| Theorem | Statement |
|---|---|
| `Erdos617.R9.statement_nine_of` | `H26 → H27 → Statement 9`: every 9-colouring of the edges of K₈₂ has 10 vertices whose K₁₀ misses a colour |
| `Erdos617.R9.floor26`, `floor27` | `P₃(26) ≥ 121` and `𝒫₃(27) = ∅`, from `H26`, `H27` and the ladder |
| `Erdos617.R9.bridge37` | `P₄(37) ≥ 192` (Sneiderman's bridge lemma) |
| `Erdos617.R9.empty2`, `empty3` | no member of the family with α ≤ 2 on 18 vertices, or α ≤ 3 on 28 |
| `Erdos617.R9.no_regular18` | no 8-regular triangle-free graph on 18 vertices has α ≤ 8 |

```
'Erdos617.R9.statement_nine_of' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The two hypotheses are the parts of Sneiderman's two terminal statements that he settles by
computer, stated for the family `Fam 3` (ten-set cap, colour density, α ≤ 3, no K₉):

```lean
def H26 : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (W : Finset V), Fam G 3 W → W.card = 26 → (∀ x ∈ W, 8 ≤ dg G x W) → P G W ≤ 240 → False
def H27 : Prop := ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (W : Finset V), Fam G 3 W → W.card = 27 → (∀ x ∈ W, 9 ≤ dg G x W) → False
```

`H26` is the degree-8 branch (his two-row exclusion, which rests on a 14-type catalogue) and the
degree-9 branch (his order-26 finite exclusion) of `P₃(26) ≥ 121`. `H27` is the degree-9 branch
(two-row exclusion) and the 10-regular endpoint (50 LRAT certificates) of `𝒫₃(27) = ∅`. The
lower-degree branches follow from `empty2`. Kang–Pikhurko and Andrásfai–Erdős–Sós are not used:
the 18-vertex case of the ladder is `no_regular18`, proved directly.

Files: `Erdos617/R9/Defs.lean` (ten-set cap, K₉ peeling, accounting), `Table.lean` (floor
tables, 83 entries), `Floors.lean` (family, density, rows), `Ladder.lean` (`no_regular18`,
`empty2`, `empty3`), `Main.lean` (hypotheses, floors at 26/27/37, Turán, peeling chain, Brooks for
k = 9, `statement_nine_of`).

## Build

```bash
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4-master lake exe cache get
lake build
```

## Files

| File | Contents |
|---|---|
| `Erdos617/Basic.lean` | degrees, pair counts, independence and clique predicates, admissibility |
| `Erdos617/Tools.lean` | averaging, neighbourhood splits, peeling and cover lemmas |
| `Erdos617/Pairs.lean` | non-adjacent pairs, and the 11-vertex bound `P_ge_58` |
| `Erdos617/Small.lean` | the 18-vertex lemma `P3` |
| `Erdos617/Q19.lean` | the 19-vertex lemma `Q19` |
| `Erdos617/Big.lean` | `H25`, `P4` and `T31` |
| `Erdos617/Brooks.lean` | Brooks's theorem, vendored from google-deepmind/formal-papers (Apache 2.0) |
| `Erdos617/Main.lean` | the statement, the least-colour argument and `statement_six` |
| `LICENSE-Brooks` | Apache License 2.0, for `Erdos617/Brooks.lean` |
| `note.md` | review of Sneiderman's r = 6 proof |
