# Erdős Problem 617, r = 6: a complete Lean proof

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

This folder is an exposition: a review of Sneiderman's r = 6 proof (`note.md`, no gap found) and a
Lean formalisation of that proof. Two of its external inputs are replaced by direct proofs: the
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
added for this Mathlib version. The case used is stated as

```lean
def BrooksSix : Prop :=
  ∀ (G : SimpleGraph (Fin 37)) [DecidableRel G.Adj], G.CliqueFree 7 →
    (∀ v, G.degree v ≤ 6) → ∃ s : Finset (Fin 37), s.card = 7 ∧ G.IsIndepSet (s : Set (Fin 37))
```

and the conditional versions `erdos617_six_of_brooks` and `statement_six_of_brooks` are kept.

Edge counts are doubled throughout: `P G W` counts ordered adjacent pairs in W.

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
