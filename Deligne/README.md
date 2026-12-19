# Deligne-type inputs for H₁ ≤ 168

Not an Erdős problem. Song and Yue's H₁ ≤ 168 paper cites distribution estimates (Polymath8a,
Theorem 2.8(iii) and (v)) whose proofs rely on Deligne's Riemann hypothesis over finite fields.
This folder states those finite-field inputs in Lean, proves what can be proved now, and states
the rest as **named hypotheses** (a `Prop` that a theorem takes as an argument), never as `axiom`.

Deligne's theorem itself is formalised in Axiom's [Weil](https://github.com/AxiomMath/weil)
library. The road from it to explicit exponential-sum bounds is not formalised anywhere; see the
plan document in the project for the tiers.

## Contents

| File | What it does | Status |
|---|---|---|
| [`Deligne/KloostermanWeil`](Deligne/KloostermanWeil) | Weil's bound \|K(a, b; p)\| ≤ 2√p for every prime, by Stepanov's method; CRT and completion | Proved. Vendored from [Lean Pool](https://github.com/LeanPool/lean-pool/pull/774), originally Charlie Dorsey's [weil-bounds-toolkit](https://github.com/charliedorsey/weil-bounds-toolkit) (Apache 2.0) |
| [`Deligne/CompleteInverseSums.lean`](Deligne/CompleteInverseSums.lean) | Song–Yue Lemma 2.22: \|∑*_u e((ru + saū)/q)\| ≤ 2^ω(q) √q √gcd(r, s, q) for squarefree q (`norm_inverseSum_le`) | Proved |
| [`Deligne/HyperKloosterman.lean`](Deligne/HyperKloosterman.lean) | Kl₃(a; p); Deligne's bound \|Kl₃(a; p)\| ≤ 3p as the hypothesis `DeligneKl3Bound`; the trivial bound (p − 1)² | Hypothesis, checked numerically for p ≤ 1000 |
| [`scripts/check_kl3.py`](scripts/check_kl3.py) | Numerical check of the Kl₃ bound | Max \|Kl₃\|/p ≈ 2.81 for p ≤ 1000 |

Still to add: the Kl₃ correlation bounds and the two-variable sum from Polymath8a Section 6
(used by Theorem 2.8(v) and (iii)), each as a numerically checked named hypothesis.

## Axioms

```
'KloostermanWeil.weil1948_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Deligne.norm_inverseSum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Deligne.norm_hyperKloosterman3_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(`lake env lean Audit.lean`.)

## Building

Lean v4.36.0 and the Mathlib commit Lean Pool uses (`fc4f59e`), so the vendored files compile
unchanged apart from their module names.

```
lake exe cache get
lake build
```
