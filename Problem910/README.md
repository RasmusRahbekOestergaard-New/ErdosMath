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
| §1–2 of the paper | building Rudin's continuum I and proving Lemmas 1–4 | in progress |

All finished files contain no `sorry`. The main theorem
`Erdos910.Rudin.rudin_CH_of_rudinContinuum` uses only the axioms `propext`, `Classical.choice`
and `Quot.sound`.

## Building

```
lake exe cache get
lake build
```

`notes.md` has the mathematical notes and the plan.
