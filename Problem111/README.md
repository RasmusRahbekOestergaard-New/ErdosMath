# Erdős Problem 111

Erdős Problem 111 ([erdosproblems.com/111](https://www.erdosproblems.com/111)), a problem of Erdős,
Hajnal and Szemerédi. Let $h_G(n)$ be the least number such that every subgraph of $G$ on $n$ vertices
can be made bipartite by deleting at most $h_G(n)$ edges. Is it true that $h_G(n)/n \to \infty$ for
every graph $G$ with chromatic number $\aleph_1$?

**Status (Dec 2026).** The site lists the problem as *open (Lean)*. A Lean proof that the answer is
**yes** exists: Plasma AI, [plasma-ai/erdos-111](https://github.com/plasma-ai/erdos-111), Palomar
registry entry `PALOMAR-2026-10-19-000007`. The formal-conjectures statement links to it. The informal
status is still "open" because no person has yet digested the proof. This folder is a step towards
that.

## Contents

| File | What it is |
|---|---|
| `exposition.md` | A self-contained human-readable proof: the reduction (Corollary from Theorem), closure chains, the invariant $J$, Lemma D, the key inequality, Lemma S, Proposition L, the Hilbert-class Proposition C, and Lemma T. Written to be submitted as a proof exposition on erdosproblems.com. |
| `Erdos111/Bridge.lean` | Lean proof that the two Lean statements of the problem are **equivalent** (see below). |
| `Erdos111/Axioms.lean` | `#print axioms` for the bridge theorems (not in the default build). |
| `notes.md` | Review notes: what I checked, what I did not, and a quirk in the formal-conjectures definition. |

## Results

| Statement | Where | Status |
|---|---|---|
| The two `chromaticCardinal` definitions agree | `Bridge.lean`, `Plasma.chromaticCardinal_eq` | proved |
| Plasma's `h G n` equals formal-conjectures' `hG G n` for every `n ≥ 1` | `Erdos111Bridge.h_eq_hG` | proved |
| Plasma's `erdos_111` (`Challenge.lean`) ⇒ formal-conjectures' `erdos_111` | `fc_erdos_111_of_plasma` | proved |
| formal-conjectures' `erdos_111` ⇒ Plasma's `erdos_111` (for `Type`) | `plasma_erdos_111_of_fc` | proved |
| By-hand check of every step of Plasma's blueprint argument | `exposition.md`, `notes.md` | done, no gaps found |
| Independent rebuild of Plasma's Lean proof | none | **not done here** (see `notes.md`) |

All bridge theorems use only `propext`, `Classical.choice` and `Quot.sound`, and contain no `sorry`.
The definitions are copied verbatim (up to namespaces) from formal-conjectures (`main`, December 2026)
and Plasma's `Challenge.lean` (commit `a65c9f8`). Both are Apache-2.0.

## Building

Same toolchain and Mathlib commit as formal-conjectures (Lean `v4.33.1`, Mathlib `0df444a`):

```
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe cache get
lake build
lake env lean Erdos111/Axioms.lean
```
