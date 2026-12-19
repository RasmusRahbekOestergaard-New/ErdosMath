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
| [`Deligne/Polymath8aSection6.lean`](Deligne/Polymath8aSection6.lean) | The black boxes of Polymath8a §6 (arXiv:1402.0811v3, p. 60): Proposition 6.11, (6.11)–(6.12), and Theorem 6.17, (6.17)–(6.18), each as `∃ C, … ≤ C √p`; bundled as `Polymath8aDeligneInputs` | Hypotheses, checked numerically |
| [`Deligne/Prop611a.lean`](Deligne/Prop611a.lean) | (6.11) for Kl₃ with C = 3 (`polymath8aProp611a`): the sum reduces to one Kloosterman sum | Proved from Weil's bound |
| [`scripts/check_kl3.py`](scripts/check_kl3.py) | Numerical check of the Kl₃ bound | Max \|Kl₃\|/p ≈ 2.81 for p ≤ 1000 |
| [`scripts/check_section6.py`](scripts/check_section6.py) | Numerical check of (6.11), (6.12), (6.17), (6.18) | Max \|sum\|/√p for 150 < p < 260: 2.0, 4.4, 2.4, 5.2; the excluded cases grow like √p |
| [`Deligne/SharifiInputs.lean`](Deligne/SharifiInputs.lean) | The finite-field inputs of Sharifi's Type III and incidence companions, behind Song–Yue's Lemmas 2.38 and 2.39: Kl₃ ≤ 3, the Fouvry–Kowalski–Michel correlation ≤ 8p√p (`FKMCorrelationBound`), Kl₄ ≤ 4p√p (`DeligneKl4Bound`), and the four-cycle Fourier estimate (`FourCycleFourierBound`); bundled as `SharifiFiniteFieldInputs`, and with Polymath8a's as `Gaps168FiniteFieldInputs` | Hypotheses, checked numerically |
| [`Deligne/MaynardLemma141.lean`](Deligne/MaynardLemma141.lean) | Maynard, *Large moduli III*, Lemma 14.1 (the Deligne input of Song–Yue's Lemma 2.37) as `MaynardLemma141`, proved from Polymath8a's (6.12) and (6.11) (`maynardLemma141_of_polymath8a`) | Proved from the Polymath8a hypotheses |
| [`scripts/check_sharifi_inputs.py`](scripts/check_sharifi_inputs.py) | Numerical check of the FKM and Kl₄ bounds | For p ≤ 300: max FKM/(p√p) ≈ 4.45 (bound 8), max \|Kl₄\|/(p√p) ≈ 3.40 (bound 4) |
| [`scripts/check_fourcycle.py`](scripts/check_fourcycle.py) | Numerical check of the four-cycle Fourier estimate | For p ≤ 47: distinct indices, all but the top four frequencies ≤ 2.7 p³; repeated indices, ≤ 7.7 p³ away from the origin, and the origin grows like p⁴ as stated |

## Where these inputs are used

Polymath8a states that the only Deligne-level inputs of its distribution estimates are the
complete sums in Proposition 6.11 and Theorem 6.17. Proposition 6.11 (m = 3) gives Corollary 6.26
and the Type III estimate, Theorem 2.8(v), cited by Song–Yue's Lemma 2.20. Theorem 6.17 gives
Corollary 6.24 and the Type I estimate on triply densely divisible moduli, Theorem 2.8(iii),
behind Song–Yue's Lemmas 2.8 and 2.17 with r = 3. So `Polymath8aDeligneInputs` (four statements)
is everything from Deligne's theory that those estimates need; proofs of (6.12), (6.17) and (6.18)
use Katz's theorem that the Kloosterman sheaf has monodromy SL₃.

Lemma 2.39 (Type III above level 0.5182) cites Song–Yue's 176 paper, Lemma 3.7(b), which cites
Sharifi's Type III companion, Theorem 1.1. Lemma 2.38 cites the 176 paper, Lemma 3.10(c), which
cites Sharifi's incidence companion, Corollary 9.3. Those companions are unrefereed and not
public; their finite-field inputs are taken from Sharifi's 182 paper, §13.1, and his Lean
development [romyar1/prime-gaps-lean](https://github.com/romyar1/prime-gaps-lean)
(`docs/assumptions.md`, `formal/TypeIIILocal.lean`), where they are explicit premises too.
`FourCycleFourierBound` mirrors his `LocalFourierHypothesis`.

Lemma 2.37 is Maynard's Proposition 5.4 in *Primes in arithmetic progressions to large moduli
III* (arXiv:2006.08250), proved in his §14. Its only Deligne input is his Lemma 14.1, a bound for
twisted correlations of Kl₃, which he proves by citing Polymath8a's Proposition 6.11. The rest
of §14 uses the Weil bound, CRT and elementary analysis. `maynardLemma141_of_polymath8a` proves
Lemma 14.1, in Maynard's normalisation, from `Polymath8aDeligneInputs`, including the case
c₂ = 0 via Kl₃(0; p) = 1/p. So Lemma 2.37 adds no new finite-field hypothesis.

## Axioms

```
'KloostermanWeil.weil1948_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Deligne.norm_inverseSum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Deligne.norm_hyperKloosterman3_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Deligne.polymath8aProp611a' depends on axioms: [propext, Classical.choice, Quot.sound]
'Deligne.maynardLemma141_of_polymath8a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(`lake env lean Audit.lean`.)

## Building

Lean v4.36.0 and the Mathlib commit Lean Pool uses (`fc4f59e`), so the vendored files compile
unchanged apart from their module names.

```
lake exe cache get
lake build
```
