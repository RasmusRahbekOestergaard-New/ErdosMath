# Vosper's theorem in ZMod p

`Vosper.lean`, written by Rasmus Rahbek Østergaard with assistance from ChatGPT, is an independent,
machine-verified proof of Vosper's theorem (A. G. Vosper, 1956), the inverse theorem for the
equality case of Cauchy–Davenport:

> Let p be prime and A, B ⊆ ℤ/pℤ with |A|, |B| ≥ 2 and |A + B| = |A| + |B| − 1 ≤ p − 2.
> Then A and B are arithmetic progressions with the same nonzero common difference.

| Lean | Statement |
|---|---|
| `Vosper.progression a d n` | the progression {a + i·d : 0 ≤ i < n} in `ZMod p` |
| `Vosper.vosper` | the theorem above: ∃ d ≠ 0, a, b with A = `progression a d #A` and B = `progression b d #B` |

The proof (about 265 lines) builds on Mathlib's Cauchy–Davenport theorem (`ZMod.cauchy_davenport`)
and follows Hamidoune's isoperimetric method: a smallest partner H of A (a 2-atom) is shown to meet
its own translates in at most one element, then to have exactly two elements, and the progressions
are recovered by counting uncovered terms. [`Vosper.pdf`](Vosper.pdf) is a two-page exposition of
the same argument (written with ChatGPT); it matches the Lean proof step by step.

Vosper's theorem is a known result and already has other Lean proofs (for example in Google
DeepMind's `formal-papers`, Meta's `atlas-lean`, and on Prove2Me as `AbelianPromises.Dichotomy.vosper`), and Mathlib has Cauchy–Davenport but not
Vosper. This is a separate, short proof, written without them.

`Vosper.vosper` uses only `propext`, `Classical.choice` and `Quot.sound`. Lean v4.33.1, Mathlib
`0df444a` (Prove2Me's default environment):

```sh
lake exe cache get && lake build
```

The result is also on Prove2Me, proved, as the [`vosper`](../../prove2me/vosper) package
([theorem page](https://prove2.me/theorems/7654af3e-a555-5e11-8cc2-227f9dd33924)).
