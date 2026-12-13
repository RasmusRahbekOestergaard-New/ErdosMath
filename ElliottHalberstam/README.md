# The Elliott–Halberstam conjecture in Lean

[Stage 9 tests at 0.5005 and 0.5001](Stage9.md) · [Lean audit](Stage9Audit.lean)

[Stage 8 results and remaining estimate](Stage8.md) · [Lean audit](Stage8Audit.lean)

Not an Erdős problem, but close to several of them: the Elliott–Halberstam conjecture says that the
primes are well distributed in arithmetic progressions on average over moduli q up to x^θ, for every
θ < 1. Writing π(x; q, a) for the number of primes p ≤ x with p ≡ a (mod q),

> for every θ < 1 and A > 0, ∑_{1 ≤ q ≤ x^θ} max_{(a,q)=1} |π(x; q, a) − π(x)/φ(q)| ≪ x / (log x)^A.

It is **open**. The Bombieri–Vinogradov theorem gives it for θ < 1/2, and Friedlander and Granville
showed it fails if the sum runs over all q ≤ x. Under it, Maynard's sieve gives bounded gaps
between primes of at most 12 (Polymath 8b).

## What is in Lean

`ElliottHalberstam/Basic.lean` (Mathlib only):

| Name | What it is |
|---|---|
| `EHLevel θ` | EH(θ), the bound above at a fixed level θ, with π(x; q, a) |
| `ElliottHalberstamConjecture` | EH(θ) for every θ < 1 (open, stated as a `Prop`) |
| `BombieriVinogradovStatement` | EH(θ) for every θ < 1/2 (**proved**: `bombieriVinogradov`, see below) |
| `FriedlanderGranvilleStatement` | Failure with the sum over all q ≤ x (**proved**, see below) |
| `FriedlanderGranvilleStrongStatement` | Failure already with the sum over q ≤ x/(log x)^B, for every B: the real Friedlander–Granville theorem (stated, not proved) |
| `EHLevelPsi θ`, `ElliottHalberstamConjecturePsi`, `BombieriVinogradovStatementPsi` | The same with ψ(x; q, a) = ∑_{n ≤ x, n ≡ a} Λ(n) and ψ(x)/φ(q), the form used by GPY, Maynard and Polymath |

Proved, with no `sorry`:

| Theorem | Statement |
|---|---|
| `elliottHalberstamConjecture_iff` | Unfolded, the conjecture has exactly the shape of the formal-conjectures statement |
| `E_one`, `EPsi_one` | The error term for q = 1 is 0 |
| `EHLevel.mono`, `EHLevelPsi.mono` | EH(θ) implies EH(θ′) for θ′ ≤ θ |
| `ehLevel_of_nonpos`, `ehLevelPsi_of_nonpos` | EH(θ) holds trivially for θ ≤ 0 |
| `ElliottHalberstamConjecture.bombieriVinogradov` (and `Psi`) | The conjecture contains the Bombieri–Vinogradov range |
| `half_le_E` | E(x; q) ≥ 1/2 for every prime q with π(x) + 1 < q, when x ≥ 2 |
| `sum_E_Icc_ge` | ∑_{q ≤ x} E(x; q) ≥ π(x)/4 − 1 |
| `friedlanderGranvilleStatement` | The bound fails with the sum over all q ≤ x |
| `FriedlanderGranvilleStrongStatement.weak` | The strong Friedlander–Granville statement implies the weak one |

```
'ElliottHalberstam.EHLevel.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'ElliottHalberstam.ehLevel_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ElliottHalberstam.ElliottHalberstamConjecture.bombieriVinogradov' depends on axioms: [propext, Classical.choice, Quot.sound]
'ElliottHalberstam.friedlanderGranvilleStatement' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(The other theorems listed give the same three axioms.)

## The π, ϑ and ψ forms of the conjecture are equivalent

Proved, with no `sorry` (`ElliottHalberstam/Equivalence.lean`):

| Theorem | Statement |
|---|---|
| `elliottHalberstamConjecture_iff_psi` | The conjecture in the π form ⇔ the conjecture in the ψ form |
| `elliottHalberstamConjecture_iff_theta` | The conjecture in the π form ⇔ the conjecture in the ϑ form |
| `bombieriVinogradovStatement_iff_psi` | The Bombieri–Vinogradov statement in the π form ⇔ in the ψ form |
| `ehLevel_of_ehLevelTheta` | For 0 < θ < θ′ ≤ 1, EH(θ′) in the ϑ form ⇒ EH(θ) in the π form |
| `ehLevelTheta_of_ehLevel` | For 0 < θ < θ′ ≤ 1, EH(θ′) in the π form ⇒ EH(θ) in the ϑ form |

```
'ElliottHalberstam.elliottHalberstamConjecture_iff_psi' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This is the classical "equivalent by partial summation" remark, carried out in two steps: ψ ⇔ ϑ
(same level θ), and ϑ ⇔ π (with an arbitrarily small loss in θ, harmless for the conjecture
and for Bombieri–Vinogradov, which quantify over an open range of θ).

### Step 1: the ψ form and the ϑ form

`ElliottHalberstam/ThetaForm.lean` adds the form with ϑ(x; q, a) = ∑_{p ≤ x, p ≡ a} log p
(`EHLevelTheta θ`, `ElliottHalberstamConjectureTheta`) and proves, with no `sorry`,

| Theorem | Statement |
|---|---|
| `ehLevelPsi_iff_ehLevelTheta` | For every θ < 1, EH(θ) in the ψ form ⇔ EH(θ) in the ϑ form |
| `elliottHalberstamConjecturePsi_iff_theta` | The conjecture in the ψ form ⇔ the conjecture in the ϑ form |
| `sum_abs_EPsi_sub_ETheta_le` | ∑_{q ≤ Q} \|E_ψ(x; q) − E_ϑ(x; q)\| ≤ 2ℓ²(Q(T+1) + 8xℓ²/T) + 2√x log x (log₂Q + 1)(1 + log Q), ℓ = 2 + log x, any T > 0 |
| `sum_card_classes_le` | Pair counting: ∑_{q ≤ Q} #{m ∈ M : f(m) ≡ a_q (q)} ≤ Q(T+1) + (2/T)∑_{m,m′} d(f(m′) − f(m)) |
| `le_totient_mul`, `sum_inv_totient_le` | q ≤ φ(q)(log₂q + 1), and ∑_{q ≤ Q} 1/φ(q) ≤ (log₂Q + 1)(1 + log Q) |
| `card_divisors_le_two_mul_sqrt`, `sum_card_divisors_le` | d(n) ≤ 2√n, and ∑_{u ≤ N} d(u) ≤ N(1 + log N) |

The two error terms differ by the proper prime powers p^k, k ≥ 2. There are about √x of them, and
the trivial bound (each modulus sees all of them) gives x^{θ + 1/2}, which is useless for
θ ≥ 1/2. The proof instead shows that a residue class mod q contains few k-th powers on average
over q: if a class holds c of the m^k, then q divides c(c − 1) differences m′^k − m^k, and
c ≤ T + 1 + c(c − 1)/T. Summing over q turns the count into a divisor sum over the differences,
which factor as (m′ − m)·(…), and that is bounded with d(n) ≤ 2√n and ∑ d(u) ≤ N(1 + log N).
(`ElliottHalberstam/PowerClasses.lean`, `ElliottHalberstam/DivisorBounds.lean`.)

### Step 2: the ϑ form and the π form

`ElliottHalberstam/PartialSummation.lean` proves, by discrete Abel summation (finite sums, no
integrals),

* `E_le_ETheta`: E(N; q) ≤ E_ϑ(N; q)/log N + ∑_{2 ≤ n < N} (1/log n − 1/log(n+1)) E_ϑ(n; q),
* `ETheta_le_E`: E_ϑ(N; q) ≤ E(N; q) log N + ∑_{2 ≤ n < N} (log(n+1) − log n) E(n; q).

Summing over q ≤ Q ≈ N^θ, the terms with Q ≤ n^θ′ are handled by the hypothesis at level θ′,
and the remaining n are at most 2N^{θ/θ′}, where the trivial bound
∑_{q ≤ Q} E(n; q) ≪ (log N)³ (n + Q) is enough (`transfer` in `Equivalence.lean`). The loss
from θ′ to θ is where the proof needs room: for small n the moduli up to N^θ are too large for
the hypothesis at n to say anything.

## The large sieve inequality

`ElliottHalberstam/LargeSieve.lean` proves the analytic large sieve inequality, the main tool in
the proof of the Bombieri–Vinogradov theorem, with no `sorry`. Write e(x) = exp(2πix) (`eC`) and
‖x‖ for the distance from x to the nearest integer (`distInt`).

> `largeSieve`: if the real numbers α_r are δ-separated modulo 1 (‖α_r − α_s‖ ≥ δ for r ≠ s),
> then for all complex a_n,
> ∑_r |∑_{n < N} a_n e((M + n)α_r)|² ≤ (4N + 5/δ + 4) ∑_{n < N} |a_n|².

```
'ElliottHalberstam.largeSieve' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The best possible constant is N + 1/δ − 1 (Selberg, Montgomery–Vaughan). The constant here is
weaker but of the same order N + 1/δ, which is what Bombieri–Vinogradov uses. The proof is
elementary and uses finite sums only:

| Step | Lemma |
|---|---|
| Duality: a bound for b ↦ ∑_n \|∑_r b_r c_{rn}\|² gives the same bound for a ↦ ∑_r \|∑_n a_n c_{rn}\|² | `duality` |
| A window of H consecutive n is covered H times by k + l, k, l < 2H | `window_le` |
| ∑_{k,l < K} \|F(c + k + l)\|² = ∑_{r,s} b_r b̄_s e(c(α_r − α_s)) D(α_r − α_s)², D the Dirichlet kernel | `sum_sum_normSq_eq` |
| \|D(β)\| · 2‖β‖ ≤ 1 | `norm_dirichlet_mul_le` |
| ∑_{s ≠ r} 1/(4‖α_s − α_r‖²) ≤ 1/δ² for δ-separated points | `sum_spaced_le` |

### The large sieve for Dirichlet characters

[`ElliottHalberstam/LargeSieveCharacters.lean`](ElliottHalberstam/LargeSieveCharacters.lean)
proves the multiplicative form, which is the form Bombieri–Vinogradov uses directly.

> `largeSieve_characters`: for Q ≥ 1, an integer M and complex a_n,
> ∑_{q ≤ Q} q/φ(q) ∑_{χ mod q primitive} |∑_{n < N} a_n χ(M + n)|² ≤ (4N + 5Q² + 4) ∑_{n < N} |a_n|².

```
'ElliottHalberstam.largeSieve_characters' depends on axioms: [propext, Classical.choice, Quot.sound]
```

| Step | Lemma |
|---|---|
| Distinct fractions b/q with q ≤ Q are 1/Q²-separated modulo 1 | `farey_spaced` |
| The large sieve at the reduced fractions b/q, q ≤ Q | `largeSieve_farey` |
| \|τ(χ)\|² = q for a primitive character χ mod q | `norm_gaussSum_sq` |
| Gauss sum expansion of a primitive character against additive characters | `sum_stdAddChar_mul_char`, `gaussSum_mul_sum` |
| Orthogonality: ∑_χ χ̄(j′) χ(j) = φ(q) if j′ = j is a unit, else 0 | `sum_conj_char_mul_char` |
| One modulus: q ∑_{χ primitive} \|∑ a_n χ̄(−(M + n))\|² ≤ φ(q) ∑_{b coprime to q} \|∑ a_n e(−(M + n)b/q)\|² | `sum_primitive_le` |

[`ElliottHalberstam/BilinearSieve.lean`](ElliottHalberstam/BilinearSieve.lean) adds the bilinear
form used for the type II sums in Bombieri–Vinogradov (`bilinear_largeSieve_characters`):
∑_{q ≤ Q} q/φ(q) ∑_{χ primitive} |∑_{m < K} a_m χ(K₀ + m)| · |∑_{n < N} b_n χ(N₀ + n)|
≤ √(4K + 5Q² + 4) · √(4N + 5Q² + 4) · ‖a‖₂ ‖b‖₂.

[`ElliottHalberstam/SiegelWalfisz.lean`](ElliottHalberstam/SiegelWalfisz.lean) records the
Siegel–Walfisz theorem as a statement (`SiegelWalfiszStatement`). It is the hypothesis of the
Bombieri–Vinogradov theorem below, and it is proved in the section after that (`siegelWalfisz`).

## Bombieri–Vinogradov from Siegel–Walfisz

[`ElliottHalberstam/BombieriVinogradov.lean`](ElliottHalberstam/BombieriVinogradov.lean) proves

> `bombieriVinogradov_of_siegelWalfisz : SiegelWalfiszStatement → BombieriVinogradovStatementPsi`,
> `bombieriVinogradovPi_of_siegelWalfisz : SiegelWalfiszStatement → BombieriVinogradovStatement`:
> if the Siegel–Walfisz theorem holds, then for every θ < 1/2 and A > 0,
> ∑_{q ≤ x^θ} max_{(a, q) = 1} |ψ(x; q, a) − ψ(x)/φ(q)| ≪_A x / (log x)^A, and the same with π.

```
'ElliottHalberstam.bombieriVinogradov_of_siegelWalfisz' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The hypothesis `SiegelWalfiszStatement` is proved in the next section, so the theorem is
unconditional:

> `bombieriVinogradov : BombieriVinogradovStatement`, `bombieriVinogradovPsi : BombieriVinogradovStatementPsi`.

```
'ElliottHalberstam.bombieriVinogradov' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There is no `sorry` and there are no extra axioms. It is still far from the Elliott–Halberstam
conjecture, which asks for the same bound for every θ < 1.

The unconditional core is the explicit inequality `sum_EPsi_le_master`
([`ElliottHalberstam/Master.lean`](ElliottHalberstam/Master.lean)): for all real x, N = ⌊x⌋ and
Q, Q₁, U, V ≥ 1,

∑_{q ≤ Q} E_ψ(x; q) ≤ (∑_{k ≤ Q} 1/φ(k)) · (∑_{2 ≤ d ≤ Q₁} d E_ψ(x; d) + (log₂ Q + 1) · `moduliBlockBound Q Q₁ U V N`) + Q² log N.

The theorem follows with Q = ⌊x^θ⌋, U = V = ⌈x^η⌉, η = (1 − 2θ)/3, Q₁ = ⌈(log x)^{A + 6}⌉, and
Siegel–Walfisz for the moduli d ≤ Q₁. The steps of the proof:

* [`ElliottHalberstam/CharacterExpansion.lean`](ElliottHalberstam/CharacterExpansion.lean):
  with ψ(x, χ) = ∑_{n ≤ x} Λ(n) χ(n) (`psiChar`), for a coprime to q,
  ψ(x; q, a) = (1/φ(q)) ∑_χ χ̄(a) ψ(x, χ) (`psiMod_eq_sum_characters`), and hence
  φ(q) E_ψ(x; q) ≤ |ψ(x, χ₀) − ψ(x)| + ∑_{χ ≠ χ₀} |ψ(x, χ)| (`totient_mul_EPsi_le`).
* [`ElliottHalberstam/Vaughan.lean`](ElliottHalberstam/Vaughan.lean): Vaughan's identity
  Λ = Λ_{≤V} + μ_{≤U} ∗ log − μ_{≤U} ∗ Λ_{≤V} ∗ ζ + μ_{>U} ∗ Λ_{>V} ∗ ζ (`vaughan_identity`),
  which splits ψ(x, χ) into type I and type II sums.

* [`ElliottHalberstam/CharacterSums.lean`](ElliottHalberstam/CharacterSums.lean): a non-principal
  character mod q sums to zero over q consecutive integers, so its sum over any interval is at
  most q in absolute value (`norm_sum_char_Ico_le`), and by Abel summation
  |∑_{m ≤ Y} χ(m) log m| ≤ q log Y (`norm_sum_char_mul_log_le`). This is the input for the type I sums.
* [`ElliottHalberstam/PrimitiveReduction.lean`](ElliottHalberstam/PrimitiveReduction.lean): if χ*
  is the primitive character inducing χ mod q, then
  |ψ(x, χ) − ψ(x, χ*)| ≤ ∑_{n ≤ x, (n, q) > 1} Λ(n) (`norm_psiChar_sub_primitive_le`).
* [`ElliottHalberstam/TypeI.lean`](ElliottHalberstam/TypeI.lean): twisting by a character is
  multiplicative for Dirichlet convolution (`twist_mul`), and the type I term of Vaughan's identity
  satisfies |∑_{n ≤ N} (μ_{≤U} ∗ log)(n) χ(n)| ≤ U q log N for non-principal χ mod q
  (`norm_sum_typeI_le`). The second type I term satisfies
  |∑_{n ≤ N} (μ_{≤U} ∗ Λ_{≤V} ∗ ζ)(n) χ(n)| ≤ U q ψ(V) (`norm_sum_typeI'_le`).
* [`ElliottHalberstam/TypeII.lean`](ElliottHalberstam/TypeII.lean): the type II term as a bilinear
  form (`sum_typeII_eq`), with coefficients c = Λ_{>V} ∗ ζ satisfying 0 ≤ c(k) ≤ log k and
  c(k) = 0 for k ≤ V. The estimate of this bilinear form is not done.

* [`ElliottHalberstam/Decoupling.lean`](ElliottHalberstam/Decoupling.lean): the bilinear large sieve
  with the two variables coupled by a condition k ≤ K(d), which is what the condition dk ≤ x in
  the type II sums needs (`bilinear_largeSieve_coupled`): for K(d) < P,
  ∑_{q ≤ Q} q/φ(q) ∑_{χ primitive} |∑_{d < D} a_d χ(d) ∑_{k ≤ K(d)} b_k χ(k)|
  ≤ (2 + log P) · √(4D + 5Q² + 4) · √(4P + 5Q² + 4) · ‖a‖₂ ‖b‖₂
  (the constant is `decoupleConst P`, bounded by `decoupleConst_le`). The proof expands the
  indicator of k ≤ K in additive characters mod P, so it is finite and uses no integrals.
* [`ElliottHalberstam/DyadicBlock.lean`](ElliottHalberstam/DyadicBlock.lean): the same inequality
  on a dyadic block M < d ≤ 2M with 1 ≤ k ≤ N/d (`bilinear_largeSieve_block`), with constant
  (2 + log(N/M + 1)) · √(4(2M + 1) + 5Q² + 4) · √(4(N/M + 1) + 5Q² + 4).
* [`ElliottHalberstam/TypeIIEstimate.lean`](ElliottHalberstam/TypeIIEstimate.lean): the type II
  estimate (`typeII_le`), obtained by summing the dyadic blocks M = 2^j U: for U, V ≥ 1,
  ∑_{q ≤ Q} q/φ(q) ∑_{χ primitive} |∑_{n ≤ N} (μ_{>U} ∗ Λ_{>V} ∗ ζ)(n) χ(n)|
  ≤ (log₂ N + 1)(2 + log(N + 1)) log N · (14N + 9QN/√V + 8QN/√U + 5Q²√N).
* [`ElliottHalberstam/PrimitiveSum.lean`](ElliottHalberstam/PrimitiveSum.lean): Vaughan's identity
  combined with the type I and type II estimates (`sum_primitive_psi_le`): for U, V ≥ 1,
  ∑_{2 ≤ q ≤ Q} q/φ(q) ∑_{χ primitive} |ψ(N, χ)|
  ≤ Q² ψ(V) + Q³ U (log N + ψ(V)) + (log₂ N + 1)(2 + log(N + 1)) log N · (14N + 9QN/√V + 8QN/√U + 5Q²√N).
  With U = V = N^{1/3}-ish this is the classical bound (N + N^{5/6} Q + N^{1/2} Q²) times logarithms.
* [`ElliottHalberstam/SmallModuli.lean`](ElliottHalberstam/SmallModuli.lean): for non-principal χ
  mod q, |ψ(x, χ)| ≤ φ(q) E_ψ(x; q) (`norm_psiChar_le`). This is how Siegel–Walfisz enters.
* [`ElliottHalberstam/PrimePowers.lean`](ElliottHalberstam/PrimePowers.lean):
  ∑_{n ≤ N, (n, q) > 1} Λ(n) ≤ q log N (`sum_vonMangoldt_not_coprime_le`).
* [`ElliottHalberstam/Conductor.lean`](ElliottHalberstam/Conductor.lean): a character mod q is
  determined by its conductor and its primitive character (`primitivePair_injective`), which
  groups the characters mod q by conductor (`sum_ne_one_le_sum_divisors`,
  `sum_divisors_weight_le`).
* [`ElliottHalberstam/Reduction.lean`](ElliottHalberstam/Reduction.lean): the reduction to
  primitive characters (`sum_EPsi_le_primitive`),
  ∑_{q ≤ Q} E_ψ(x; q) ≤ (∑_{k ≤ Q} 1/φ(k)) ∑_{2 ≤ d ≤ Q} (1/φ(d)) ∑_{χ primitive mod d} |ψ(x, χ)| + Q² log x.
* [`ElliottHalberstam/LargeModuli.lean`](ElliottHalberstam/LargeModuli.lean): the moduli
  Q₁ < d ≤ Q, split into dyadic ranges (`sum_large_moduli_le`).
* [`ElliottHalberstam/Asymptotics.lean`](ElliottHalberstam/Asymptotics.lean): the elementary
  estimates for the final step, including L^k x^β ≤ C x/L^A for β < 1 (`absorb`).

## The proof of Siegel–Walfisz

`siegelWalfisz : SiegelWalfiszStatement` is proved in five stages. Stages 3 and 4 are stated
assuming Siegel's theorem (`SiegelStatement`), and stage 5 proves Siegel's theorem (`siegel`).
The constants are not effective, as always with Siegel's theorem.

```
'ElliottHalberstam.siegel' depends on axioms: [propext, Classical.choice, Quot.sound]
'ElliottHalberstam.siegelWalfisz' depends on axioms: [propext, Classical.choice, Quot.sound]
```

1. **Reduction to character sums (done).**
   [`ElliottHalberstam/SiegelWalfiszReduction.lean`](ElliottHalberstam/SiegelWalfiszReduction.lean)
   states `SiegelWalfiszCharStatement`: for every A > 0 there is C with
   |ψ(x, χ)| ≤ C x/(log x)^A for all x > 2, all q ≤ (log x)^A and all non-principal χ mod q.
   It proves `siegelWalfisz_of_char : SiegelWalfiszCharStatement → SiegelWalfiszStatement`, and
   hence `bombieriVinogradov_of_char` and `bombieriVinogradovPi_of_char`. For q ≤ (log x)^(2A+2)
   the character expansion gives φ(q) E_ψ(x; q) ≤ ∑_{χ ≠ 1} |ψ(x, χ)|. For larger q the trivial
   bound E_ψ(x; q) ≤ (x/q + 1) log x + 3 x log x/√q (`EPsi_le_trivial`) is enough. No prime
   number theorem is needed, because the main term in E_ψ is ψ(x)/φ(q) and not x/φ(q).
2. **Dirichlet series bounds to the right of Re s = 1 (done).**
   [`ElliottHalberstam/DirichletSeriesBounds.lean`](ElliottHalberstam/DirichletSeriesBounds.lean)
   proves, for every j, a constant C_j such that for every modulus q, every non-principal χ mod q
   and every s with Re s ≥ 1,
   |∑ₙ χ(n) (log n)^j n^{-s}| ≤ C_j (1 + log(q (j + |s|)))^{j+1}
   (`exists_norm_LSeries_char_le`; the general statement `exists_norm_LSeries_periodic_le` is for
   any q-periodic sequence of mean zero bounded by 1). These are the values of L(s, χ) and of its
   derivatives, and the bound does not degenerate as Re s → 1. For the principal character
   |L(s, χ₀)| ≤ 2/|s − 1| + C (1 + log(q |s|)) (`exists_norm_LSeries_principal_le`), and for the
   zeta series |∑ n^{-s}| ≤ 2/|s − 1| + 6 (1 + log |s|) (`norm_LSeries_one_le`). The proofs are
   partial summation.
3. **Lower bounds for |L(s, χ)| for Re s > 1 (done, assuming Siegel's theorem for real χ).**
   [`ElliottHalberstam/LFunctionLowerBounds.lean`](ElliottHalberstam/LFunctionLowerBounds.lean).
   Write σ = Re s, t = Im s, with 1 < σ ≤ 2. From the 3-4-1 inequality
   |L(σ, χ₀)|³ |L(σ + it, χ)|⁴ |L(σ + 2it, χ²)| ≥ 1 (in Mathlib) and stage 2:
   * if χ² ≠ 1 then |L(s, χ)| ≥ c (σ − 1)^{3/4}/(1 + log(q|s|))
     (`exists_le_norm_LSeries_of_sq_ne_one`, unconditional);
   * if χ² = 1 and |t| ≥ τ then |L(s, χ)| ≥ c (σ − 1)^{3/4} τ/(1 + log(q|s|))
     (`exists_le_norm_LSeries_of_sq_eq_one`, unconditional).

   Near the real axis a real character needs a lower bound for L(1, χ). `SiegelStatement` records
   Siegel's theorem, L(1, χ) ≥ c(ε) q^{−ε} for real non-principal χ (proved in stage 5). With
   |L(s, χ) − L(1, χ)| ≤ C |s − 1| (1 + log q)² (`exists_norm_LFunction_one_sub_le`) it gives,
   for every non-principal χ and σ − 1 ≤ c q^{−ε},
   |L(s, χ)| ≥ c (σ − 1)^{3/4} q^{−ε}/(1 + log(q|s|)) (`exists_le_norm_LSeries_of_siegel`).
4. **From L-function bounds to ψ(x, χ) (done, assuming Siegel's theorem).** Four files.
   * [`ElliottHalberstam/LogDerivBounds.lean`](ElliottHalberstam/LogDerivBounds.lean): the series
     D_k(s) = ∑ χ(n) Λ(n) (log n)^k n^{-s} and W_j(s) = ∑ χ(n) (log n)^j n^{-s} satisfy the
     Leibniz identities W_{m+1} = ∑_{i+j=m} (m choose i) D_i W_j
     (`LSeries_logMul_iterate_leibniz`), which determine the D_k recursively, so by
     stages 2 and 3, for σ − 1 ≤ c q^{−ε},
     |D_k(s)| ≤ M ((1 + log(q (k + 1 + |s|)))³ (σ − 1)^{−3/4} q^ε)^{k+1}
     (`exists_norm_LSeries_vonMangoldt_le_of_siegel`).
   * [`ElliottHalberstam/PerronKernel.lean`](ElliottHalberstam/PerronKernel.lean): a Perron-type
     formula with the kernel 1/(s(s+1)), proved by Fourier inversion. For c ≥ 1 the integral of
     u^{c+it}/((c+it)(c+1+it)) dt/2π is 1 − 1/u for u ≥ 1 and 0 for u ≤ 1
     (`integral_cpow_mul_perronKernel`). Hence a bound for an absolutely convergent Dirichlet
     series on the line Re s = c bounds ∑_{n ≤ y} a(n)(1 − n/y)
     (`norm_sum_smooth_le_of_LSeries_bound`).
   * [`ElliottHalberstam/SmoothedSums.lean`](ElliottHalberstam/SmoothedSums.lean) and
     [`ElliottHalberstam/UnsmoothedSums.lean`](ElliottHalberstam/UnsmoothedSums.lean): on the line
     Re s = 1 + 1/log y this gives, for q ≤ (log y)^A,
     |∑_{n ≤ y} χ(n) Λ(n) (log n)^k (1 − n/y)| ≤ C y (log y)^{7(k+1)/8}
     (`exists_norm_sum_vmLog_smooth_le`), and after removing the weight 1 − n/y by differencing,
     |∑_{n ≤ y} χ(n) Λ(n) (log n)^k| ≤ C y (log y)^{15(k+1)/16} (`exists_norm_sum_vmLog_le`).
     The trivial bound is y (log y)^{k+1}, so the saving is (log y)^{(k+1)/16}, as large as wanted.
   * [`ElliottHalberstam/SiegelWalfiszChar.lean`](ElliottHalberstam/SiegelWalfiszChar.lean): take
     k about 16A and remove (log n)^k by partial summation on √x < n ≤ x. This proves
     `siegelWalfiszChar_of_siegel : SiegelStatement → SiegelWalfiszCharStatement`, and with
     stage 1 and Bombieri–Vinogradov above,
     `siegelWalfisz_of_siegel : SiegelStatement → SiegelWalfiszStatement`,
     `bombieriVinogradov_of_siegel : SiegelStatement → BombieriVinogradovStatementPsi`,
     `bombieriVinogradovPi_of_siegel : SiegelStatement → BombieriVinogradovStatement`.

   No zero-free region to the left of Re s = 1 and no analytic continuation of L'/L is used.
   The only other input to Bombieri–Vinogradov is `SiegelStatement`.
5. **Siegel's theorem (done).** `siegel : SiegelStatement`: for every ε > 0 there is c > 0 with
   L(1, χ) ≥ c q^{−ε} for every real non-principal χ mod q. The proof is Estermann's.
   * [`ElliottHalberstam/EstermannCore.lean`](ElliottHalberstam/EstermannCore.lean): let
     F(s) = ∑ a(n) n^{-s} with a(n) ≥ 0, a(1) ≥ 1, and F(s) = H(s) + λ/(s − 1) with H entire
     and λ ≥ 0. Then H(s) = ∑ₙ (bₙ − λ)(2 − s)ⁿ with bₙ ≥ 0, b₀ ≥ 1, and Cauchy's estimate
     gives |bₙ − λ| ≤ B (2/3)ⁿ if |H| ≤ B on |s − 2| = 3/2. So if F(β) ≤ 0 for a real
     β ∈ [7/8, 1) then 1/2 ≤ λ (1/(1 − β) + M (2 − β)^M) once 4B(3/4)^M ≤ 1/2
     (`half_le_residue_mul`).
   * [`ElliottHalberstam/LFunctionStrip.lean`](ElliottHalberstam/LFunctionStrip.lean): for a
     q-periodic Φ of mean zero, L(s, Φ) = ∑ₙ S(n)(n^{-s} − (n+1)^{-s}) for Re s > 0, where S is
     the summatory function (`LFunction_eq_stripSeries`, by partial summation and the identity
     theorem). Hence |L(s, χ)| ≤ K q |s| for Re s ≥ 1/2
     (`exists_norm_LFunction_char_le_of_half_le_re`).
   * [`ElliottHalberstam/SiegelCoefficients.lean`](ElliottHalberstam/SiegelCoefficients.lean):
     for real χ₁, χ₂ the series ζ(s) L(s, χ₁) L(s, χ₂) L(s, χ₁χ₂) has non-negative coefficients
     (`fourCoeff_nonneg`).
   * [`ElliottHalberstam/SiegelApplication.lean`](ElliottHalberstam/SiegelApplication.lean): for
     P entire with ζ(s)P(s) = ∑ a(n) n^{-s}, a ≥ 0, a(1) = 1, |P| ≤ B₀ on the circle and
     Re(ζ(β)P(β)) ≤ 0: 1 − β ≤ C B₀^{8(1 − β)} P(1) (`exists_residue_lower_bound`).
   * [`ElliottHalberstam/SiegelRealZeros.lean`](ElliottHalberstam/SiegelRealZeros.lean): for a
     real χ ≠ 1, L(σ, χ) is real for real σ > 0, L(1, χ) > 0, and a negative value L(β, χ) < 0
     forces a zero in (β, 1) (`exists_zero_of_re_neg`). Also Re ζ(β) < 0 for β < 1 close to 1.
   * [`ElliottHalberstam/SiegelTheorem.lean`](ElliottHalberstam/SiegelTheorem.lean): fix β close
     to 1 with ζ(β) < 0. If ζ(β)L(β, χ) ≤ 0 for every real χ, apply the inequality to ζ(s)L(s, χ).
     Otherwise some χ₁ has a real zero β₁ ∈ (β, 1), and for any other χ the inequality for the
     four-fold product at β₁ gives the bound (if χ₁χ is principal, χ also vanishes at β₁ and the
     product ζ(s)L(s, χ) is used instead). The same file states the unconditional theorems
     `siegelWalfisz`, `bombieriVinogradovPsi` and `bombieriVinogradov`.

## The Barban–Davenport–Halberstam theorem

[`ElliottHalberstam/BarbanDavenportHalberstam.lean`](ElliottHalberstam/BarbanDavenportHalberstam.lean)
proves the mean-square companion of Bombieri–Vinogradov, with no `sorry`. Write

V(x, Q) = ∑_{q ≤ Q} ∑_{(a, q) = 1} (ψ(x; q, a) − ψ(x)/φ(q))² (`varianceBDH`).

> `barbanDavenportHalberstam : BarbanDavenportHalberstamStatement`: for every A > 0 there is C
> with V(x, Q) ≤ C (x Q log x + x²/(log x)^A) for all real x > 2 and natural Q ≤ x.
>
> `barbanDavenportHalberstam_range`: V(x, Q) ≤ C x Q log x for x/(log x)^A ≤ Q ≤ x.

```
'ElliottHalberstam.barbanDavenportHalberstam' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The main term is ψ(x)/φ(q), as in the rest of this folder. The textbook form with x/φ(q) also
needs the prime number theorem with error x/(log x)^A, which is not in Mathlib.

| Step | Lemma |
|---|---|
| Parseval: φ(q) ∑_a (ψ(x; q, a) − ψ(x)/φ(q))² = ∑_χ \|ψ(x, χ) − [χ = χ₀] ψ(x)\|² | `sum_units_sq_eq` |
| Pass to primitive characters, losing 2 (∑_{n ≤ x, (n,q) > 1} Λ(n))² ≤ 18 (log x)⁴ per modulus | `sum_units_sq_le`, `sum_vonMangoldt_not_coprime_le_sq` |
| Group by conductor d with q = d k: ∑_{q ≤ Q} (1/φ(q)) ∑_{d ∣ q} P(d) ≤ ∑_{k ≤ Q} (1/φ(k)) ∑_{d ≤ Q/k} P(d)/φ(d) | `sum_divisors_weight_le'` |
| Conductors d ≤ (log x)^{A+3}: Siegel–Walfisz | `inv_totient_mul_primSq_le` |
| Large sieve applied to Λ: ∑_{d ≤ r} (d/φ(d)) ∑*_χ \|ψ(x, χ)\|² ≤ (4N + 5r² + 4) ∑ Λ(n)² | `sum_primSq_le` |
| Partial summation: if ∑_{d ≤ r} a_d ≤ α + βr² then ∑_{Q₁ < d ≤ R} a_d/d ≤ 2α/Q₁ + 2βR | `sum_Ioc_div_le` |
| ∑ Λ(n)² ≤ 7 x log x (Chebyshev's bound from Mathlib), and ∑_k 1/(k φ(k)) < ∞ | `sum_vonMangoldt_sq_le`, `exists_sum_inv_totient_div_le` |

Keeping the cofactor k (rather than bounding ∑_{k ≤ Q} 1/φ(k) by (log Q)² up front, as the
Bombieri–Vinogradov reduction does) and Chebyshev's bound are what give the sharp factor log x.

## The endpoint is elementary in the form usually written down

`ElliottHalberstam/Endpoint.lean` proves `FriedlanderGranvilleStatement`, which formal-conjectures
lists as the Friedlander–Granville theorem and leaves as `sorry`. With the sum over **all** q ≤ x
no deep input is needed. Take a prime q with π(x) + 1 < q ≤ x. There are q − 1 > π(x) reduced
classes mod q and only π(x) primes up to x, so some reduced class has no prime, while the class of
2 has one. So E(x; q) ≥ 1/2 whatever π(x)/φ(q) is. There are at least π(x)/2 − 2 such q, hence
∑_{q ≤ x} E(x; q) ≥ π(x)/4 − 1, and Chebyshev's bound π(x) ≫ x / log x (in Mathlib) shows this is
not O(x / (log x)²).

This is not a new theorem and it is not what Friedlander and Granville proved. Their result is
that the bound fails already for q ≤ x/(log x)^B, for every B, which needs their work on
irregularities of primes in progressions (Maier's method). That is recorded as
`FriedlanderGranvilleStrongStatement`, unproved.

## A primitive-character criterion for the full conjecture

[`PrimitiveCancellation.lean`](ElliottHalberstam/PrimitiveCancellation.lean) keeps the character
phases in the expansion of the error. For each reduced residue a modulo q, form

$$W(x,q,a)=\sum_{\substack{\chi\bmod q \\ \chi\ne\chi_0}}
\overline{\chi(a)}\,\psi(x,\chi^*),\qquad
E_*(x,q)=\max_{(a,q)=1}\frac{|W(x,q,a)|}{\varphi(q)},$$

where χ* is the primitive character inducing χ. The sum still runs over characters modulo q.
Keeping the absolute value outside it allows cancellation between characters.

* `primitiveWave_error` bounds the change in each normalised discrepancy by
  ω(q) log ⌊x⌋, where ω counts distinct prime factors. Each prime dividing q contributes
  at most log ⌊x⌋ from its powers. The principal character accounts for one of the φ(q) errors.
* `sum_abs_EPsi_sub_EPrimitive_le` gives
  $\sum_{1\le q\le Q}|E_\psi(x,q)-E_*(x,q)|\le 3Q(\log x)^2$ for $x>2$ and $Q\le x$.
  For $Q\le x^\theta$ with fixed $\theta<1$, this is smaller than $x/(\log x)^A$
  for all sufficiently large x, for every fixed A.
* `ehLevelPsi_iff_primitiveCancellation` preserves each fixed level below 1.
  `elliottHalberstamConjecture_iff_primitiveCancellation` transfers this to the full π conjecture.

The remaining problem is to bound the sum of $E_*(x,q)$ over q. Taking absolute values
term by term inside W loses the cancellation this criterion retains. This reduction alone
does not extend the known range of levels.

To check the reduction separately, run `lake build ElliottHalberstam.PrimitiveCancellation`.

## Stage 7 — Removing small conductors

[`LargeConductor.lean`](ElliottHalberstam/LargeConductor.lean) reduces the full conjecture to a
sum over large moduli and large conductors. The estimate on that remaining sum is open.

For a nonprincipal character χ modulo q write f(χ) for its conductor and χ* for its primitive
inducer. With $D=\lfloor (\log x)^B\rfloor$, the quantity `ELarge x D q` for q ≥ 1 is

$$
E_{>D}(x,q)=\max_{(a,q)=1}\frac{1}{\varphi(q)}
\left|\sum_{\substack{\chi\bmod q,\ \chi\ne\chi_0 \\ f(\chi)>D}}
\overline{\chi(a)}\,\psi(x,\chi^*)\right|.
$$

The phase is evaluated at the original modulus. A small conductor can occur even for
a large modulus, so the two cutoffs serve different purposes.

### What the proof removes

1. `primitiveWave_split` partitions the sum at D. The small side includes equality.
2. `sum_smallConductorMass_le` groups the discarded terms by primitive conductor and
   sums over multiples of that conductor. For all natural D and Q, the total discarded
   mass is at most
   $\left(\sum_{k\le Q}1/\varphi(k)\right)\sum_{2\le d\le D}d E_\psi(x,d)$.
3. `smallConductorMass_saving` uses Siegel–Walfisz with exponent $A+2B+2$.
   The factor $D^2$ costs at most $(\log x)^{2B}$ and the reciprocal totient sum costs
   at most $8(\log x)^2$. Thus for $x>2$, $Q\le x$, $0\le D\le(\log x)^B$, $A>0$ and $B\ge0$,
   `sum_abs_EPrimitive_sub_ELarge_saving` gives
   $\sum_{q\le Q}|E_*(x,q)-E_{>D}(x,q)|\le K_{A,B}x/(\log x)^A$.
   The two maxima may occur at different residues.
4. `largeConductorBound_iff_tail` uses Bombieri–Vinogradov to remove all
   $q\le x^\sigma$ for any fixed $\sigma<1/2$.

### Remaining estimate

Fix, for example, $\sigma=0.49$. The theorem
`elliottHalberstamConjecture_iff_largeConductorTail` proves that the original π
conjecture is equivalent to the following assertion. For every $1/2<\theta<1$ and
$A>0$ there exist $B>0$ and $C>0$ such that for every real $x>2$,

$$
\sum_{x^\sigma<q\le x^\theta} E_{>\lfloor(\log x)^B\rfloor}(x,q)
\le C\frac{x}{(\log x)^A}.
$$

B and C may depend on the exponents and must be fixed before choosing x.
The level 1/2 follows from any larger level by monotonicity. The result gives
no new unconditional level at or above 1/2.

### Verification

Run the following from the directory containing `lakefile.toml`.

```sh
lake exe cache get
lake build
lake env lean Stage7Audit.lean
```

The audit lists the axioms of every theorem in the module and checks concrete
examples at level 0.49.

## How far a proof of the conjecture itself can get

We have no proof of the conjecture and no idea that goes beyond the literature. Where the known
methods stop:

* **θ < 1/2 (Bombieri–Vinogradov).** The proof (formalised above) uses the large sieve inequality, a combinatorial
  identity for Λ (Vaughan), and the Siegel–Walfisz theorem for small moduli. The large sieve
  bounds ∑_{q ≤ Q} ∑_χ |∑_{n ≤ N} a_n χ(n)|² by (N + Q²)∑|a_n|², and the Q² term is what
  caps the method at Q = x^{1/2}. Reaching θ = 1/2 this way is as strong as the generalised
  Riemann hypothesis on average, and no one knows how to get past it for general moduli with the
  maximum over a.
* **θ slightly above 1/2.** Bombieri–Friedlander–Iwaniec, Zhang and Polymath 8a go beyond 1/2
  (up to about 1/2 + 7/300), but only for a fixed residue or for smooth moduli, without the
  maximum over a. They rely on Deligne's bounds for Kloosterman-type sums. None of this gives
  EH(θ) as stated for any θ > 1/2. The [`Kloosterman`](../Kloosterman) folder starts on the
  exponential sums these results need.
* **θ near 1.** Nothing is known. Friedlander–Granville shows the statement cannot be pushed to
  q ≤ x/(log x)^B, so any proof has to use the x^θ cutoff.

Bombieri–Vinogradov is now formalised here unconditionally (`bombieriVinogradov`), including the
Siegel–Walfisz theorem and Siegel's theorem. This is EH(θ) for θ < 1/2 and does not prove the
conjecture.

## Bounded gaps between primes

`ElliottHalberstam/PrimeGapsBridge.lean` proves, with no `sorry`, the Bombieri–Vinogradov
hypothesis `BombieriVinogradov` of [AxiomMath/PrimeGapsLib](https://github.com/AxiomMath/PrimeGapsLib)
(copied verbatim as `PrimeGapsChallenge.BombieriVinogradov`) from `bombieriVinogradov`:

| Theorem | Statement |
|---|---|
| `primeGapsBombieriVinogradov` | PrimeGapsLib's form of Bombieri–Vinogradov: real x ≥ 3, A ≥ 1, q ≤ x^θ |
| `E_le_succ` | The trivial bound E(n; q) ≤ n + 1 |

With it, [`BoundedGaps`](../BoundedGaps) proves p_{n+1} − p_n ≤ 246 for infinitely many n,
unconditionally.

## Prior art

The π form is the statement `ElliottHalberstamConjecture.elliott_halberstam` of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/Wikipedia/ElliottHalberstamConjecture.lean`, Apache 2.0), which also states the
Bombieri–Vinogradov and Friedlander–Granville variants. We follow its conventions (integer x > 2,
q from 1 to ⌊x^θ⌋, an explicit constant C) and restate it here so the project needs only Mathlib.

## Building

```
lake exe cache get
lake build
```

## References

* P. D. T. A. Elliott and H. Halberstam, *A conjecture in prime number theory*, Symposia
  Mathematica IV (1968/69), 59–72.
* M. B. Barban, *The "large sieve" method and its applications in the theory of numbers*, Russian
  Math. Surveys 21 (1966), 49–103; H. Davenport and H. Halberstam, *Primes in arithmetic
  progressions*, Michigan Math. J. 13 (1966), 485–489; H. Davenport, *Multiplicative Number
  Theory*, ch. 29.
* J. Friedlander and A. Granville, *Limitations to the equi-distribution of primes I*, Ann. of
  Math. 129 (1989), 363–382.
* D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals containing many primes*,
  Res. Math. Sci. 1 (2014).
