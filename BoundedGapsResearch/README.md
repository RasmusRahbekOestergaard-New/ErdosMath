# Bounded gaps between primes: how could the bound go lower?

Not an Erdős problem. A research note on lowering H₁ = liminf (p_{n+1} − p_n), written
13 December 2026. It surveys where the bound stands, reproduces the sieve numerics behind it, and
sets out which levers are worth pulling. Everything here is a **computer check or a survey**; nothing
is proved in Lean. The Lean formalisation of the Maynard–Tao sieve is a separate piece of work.

## 1. Where the bound stands (December 2026)

The picture has moved a lot in 2026. Only the first two rows are refereed or long established; the
rest are recent preprints, several of them AI-assisted, and none is peer reviewed yet.

| Bound | k | Who | Status |
|---|---|---|---|
| 246 | 50 | Polymath8b (2014) | Refereed. Formalised in Lean by Axiom (PrimeGapsLib, Aug 2026), **assuming Bombieri–Vinogradov as a hypothesis** |
| 240 | 49 | Stadlmann, [arXiv 2608.31126](https://arxiv.org/abs/2608.31126) (Aug 2026) | Human-written preprint. BV on part of the support, Zhang-type estimates for smooth moduli on the rest |
| 236 | 48 | Song–Yue, [ePrint 2026/1893](https://eprint.iacr.org/2026/1893) | Preprint |
| 212 | 45 | Axiom Math + human co-authors ([summary](https://vibemathed.com/problem/bounded-prime-gaps-at-most-212)) | Preprint; Lean certificate conditional on five equidistribution estimates and a variational certificate |
| 186 | 40 | OpenAI, [short_gaps.pdf](https://cdn.openai.com/pdf/51126fac-1b68-4128-9666-c908bcc16033/short_gaps.pdf) | Preprint; Lean development conditional on numerical integral bounds and finite-field exponential-sum bounds |
| 182 | 39 | Sharifi / GPT-6 Astra, [bundle](https://www.math.ucla.edu/~sharifi/AI/prime_gaps_182_expository_bundle.pdf) | Preprint; Lean proves the deduction from 262 integral inequalities and other stated premises |
| 176 | 38 | Song–Yue, [arXiv 2612.03693](https://arxiv.org/pdf/2612.03693) (Dec 2026) | Preprint; margin about 1/50000; some internal inconsistencies reported |

Conditional bounds are unchanged: **12** under Elliott–Halberstam (k = 5), **6** under generalised EH
(k = 3), and the parity barrier stops these sieve methods at 6, so twin primes need a new idea.

All post-240 work uses the same recipe: level of distribution x^{1/2+2ω} for smooth or
well-factorable moduli (effective level about 0.5253, i.e. ω ≈ 0.0126, for the prime minorant),
Bombieri–Vinogradov elsewhere, Stadlmann's signed minorant for the primes, and a carefully
enlarged sieve support solved numerically.

## 2. What we computed

Scripts are in [`scripts/`](scripts), raw output in [`data/`](data). Python 3 with `mpmath`.

### 2a. Maynard's M_k, reproduced

[`scripts/maynard_mk.py`](scripts/maynard_mk.py) computes lower bounds for Maynard's variational
quantity M_k on the plain simplex, with test functions F = Σ c_{a,b} (1−P₁)^a P₂^b
(degree a + 2b ≤ d). Gram matrices are exact rationals; the eigenproblem is solved at 400 digits.

It reproduces the classical numbers: **M₅ ≥ 2.0041** (Maynard's "M₅ > 2", giving 12 under EH)
and **M₁₀₅ ≥ 4.0021** at d = 11 (Maynard's "M₁₀₅ > 4", giving 600 from BV). Selected values
(full table in [`data/mk_d11.txt`](data/mk_d11.txt)):

| k | M_k ≥ (d=11) | M_k ≥ (d=15) | upper bound (k/(k−1)) log k | level θ needed, plain simplex |
|---|---|---|---|---|
| 4 | 1.8440 | | 1.8484 | > 1 (impossible) |
| 5 | 2.0041 | 2.0041 | 2.0118 | 0.994 – 0.998 |
| 36 | 3.4576 | 3.4578 | 3.6859 | 0.543 – 0.578 |
| 37 | 3.4751 | 3.4753 | 3.7112 | 0.539 – 0.576 |
| 38 | 3.4920 | 3.4923 | 3.7359 | 0.535 – 0.573 |
| 40 | 3.5241 | 3.5245 | 3.7835 | 0.529 – 0.568 |
| 50 | 3.6569 | 3.6578 | 3.9919 | 0.501 – 0.547 |
| 105 | 4.0021 | 4.0139 | 4.6987 | 0.426 – 0.500 |

The last column is the range of θ with M_k > 2/θ, between our lower bound and the known upper bound.

### 2b. Narrowest admissible tuples

[`scripts/admissible.py`](scripts/admissible.py) finds narrow admissible k-tuples by randomised
greedy sieving and checks admissibility exactly. It reproduces every diameter used in the papers
above (246, 240, 236, 212, 186, 182, 176 for k = 50, 49, 48, 45, 40, 39, 38), so we trust its
values for smaller k as the next targets ([`data/tuples.txt`](data/tuples.txt) has explicit tuples).
These are upper bounds found by search; we did not prove them minimal.

| k | 30 | 31 | 32 | 33 | 34 | 35 | 36 | **37** | 38 | 39 | 40 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| H(k) ≤ | 136 | 140 | 146 | 152 | 156 | 158 | 162 | **168** | 176 | 182 | 186 |

The next step, k = 37, is unusually valuable: it saves 8 (176 → 168).

## 3. What the numbers say

1. **The sieve side, not the level side, has done most of the work.** With the plain simplex and a
   level of 0.5253 for *all* moduli, you would need M_k > 3.807, which our basis first reaches at k = 67
   (M₆₇ ≥ 3.812, and H(67) ≤ 350). The preprints reach k = 38 with the same level only because of enlarged supports, the
   signed minorant and the BV/smooth split. Likewise at level 1/2, the plain simplex needs
   k = 105 while Polymath's enlarged support gets k = 50.
2. **Raising the polynomial degree on the plain simplex is exhausted near k ≈ 40.** Going from
   d = 11 to d = 15 moves M₃₈ by only 3·10⁻⁴ (it moves M₁₀₅ by 0.012). Gains must come from the
   *shape* of the support and from better bases there (the 182 paper's splines point this way),
   not from higher degree.
3. **The margin per step is small but not tiny.** M₃₇/M₃₈ ≈ 0.9952, so one step down needs about
   0.5% more sieve efficiency. If the effective level is what moves, a rough scaling
   θ_k ≈ 0.5253 · M₃₈/M_k says k = 37 needs θ ≈ 0.528 (ω ≈ 0.0139), k = 36 needs θ ≈ 0.531
   (ω ≈ 0.0153), and k = 30 needs θ ≈ 0.550 (ω ≈ 0.025). The current margin is about 1/50000,
   so k = 37 needs a genuinely new input, not tuning. (This scaling is a heuristic; it assumes the
   preprints' gains carry over proportionally.)
4. **Under EH alone, 12 is stuck for these methods.** Plain M₄ ≤ 1.848 < 2, and Polymath8b's
   enlarged supports did not reach k = 4 either. Getting 8 under EH needs something beyond the
   support of the sieve, e.g. a partial GEH for specific convolutions.

## 4. Most promising angles, ranked

1. **Independently check the recent certificates (most valuable for us, and doable now).** The
   176–212 claims rest on numerical variational certificates and thin margins (about 1/50000 for 176,
   about 6.5·10⁻⁵ for 182), and the 176 preprint is reported to be internally inconsistent. Our
   exact-rational Gram matrix code is a natural base for re-deriving those inequalities with
   interval arithmetic. A confirmed or refuted 176 is a real contribution.
2. **Unconditional 246 in Lean.** Axiom's PrimeGapsLib proves 246 assuming Bombieri–Vinogradov as a
   hypothesis; this repository proves BV unconditionally ([ElliottHalberstam](../ElliottHalberstam)).
   Bridging the two statements would give, as far as we know, the first fully unconditional Lean proof
   of bounded gaps. This belongs with the Maynard–Tao formalisation work.
3. **Better support regions (sieve side).** Optimise over supports adapted to the BV/smooth split,
   e.g. different truncations per coordinate signature, with spline bases. Point 1 of §3 says this is
   where the historical gains came from. Our code can be extended from the simplex to such regions.
4. **Raise ω for smooth / well-factorable moduli (level side).** The ceiling is set by the Type III
   (Deligne / Kloosterman-sum) and Type II (dispersion) estimates, around level 21/40 to 0.5253.
   Each extra 10% in ω is roughly one k step (about 6 to 8 in the gap). This is hard analytic number
   theory, not something to test numerically.
5. **Aim at k = 37 specifically.** It is the cheapest next target per unit of gain (176 → 168).

## 5. Update, 14 December 2026: 168 is claimed, and 166 is not a tuple width

A claim of **168** from 37-tuples appeared on 13 December (Xinrui Li,
[PrimeGaps168](https://github.com/Clrs17/PrimeGaps168); Lean proof conditional on seven analytic
inputs and 60 integral inequalities; normalised surplus 0.000596). Its introduction also cites
conditional claims of 160/156 (Liu) and 158 (Glazer), which rest on a hybrid large-sieve estimate;
we have not read or checked those.

**Exact H(k) (computed, exhaustive).** [`scripts/exact_hk.cpp`](scripts/exact_hk.cpp) enumerates
every choice of one removed residue class per odd prime ≤ k, and
[`scripts/exact_hk_check.cpp`](scripts/exact_hk_check.cpp) is an independent element-by-element
backtracking search. Both agree: **H(36) = 162, H(37) = 168, H(38) = 176**, and there is no
admissible 37-tuple of diameter ≤ 166. The table in §2b is therefore exact (with H(30) corrected
from 138 to 136); see [`data/exact_hk_table.txt`](data/exact_hk_table.txt) for k = 2..50 and
[`data/exact_hk_crosscheck.txt`](data/exact_hk_crosscheck.txt). Below 168 the possible tuple
widths are 162, 158, 156, 152; never 166, 164 or 160.

**Could 166 come from excluding the endpoint pair? (argument, not machine-checked.)** Both
168-wide 37-tuples become 166-wide or 162-wide when one endpoint is dropped, so "two primes, not
both endpoints" would give 166. But any criterion whose prime side is linear in per-position
weights is convex and symmetric in the two endpoint weights, so its optimum under c₁ + c₃₇ ≤ 1 is
at a corner, which is the 36-tuple problem. Within this family 166 is never easier than 162.

**Sharper M_k (computed).** [`scripts/mk_sym.py`](scripts/mk_sym.py) uses Polymath8b's full
symmetric-polynomial basis with exact rational evaluation ([`data/mk_sym.txt`](data/mk_sym.txt)).
At degree 14: M₃₅ ≥ 3.6045, M₃₆ ≥ 3.6276, M₃₇ ≥ 3.6498, M₃₈ ≥ 3.6713, and M₅₀ ≥ 3.879. This
supersedes §2a and §3: the P₁, P₂ basis there gives valid but weak lower bounds, the plain-simplex
crossover at level 0.5253 is near k ≈ 45–50 rather than 67, and "degree is exhausted" was an
artefact of that basis.

**Distance to 162 (heuristic).** M₃₆/M₃₇ ≈ 0.994, so k = 36 needs about 0.55–0.6% more sieve
efficiency, while the 168 paper has 0.06% to spare: roughly a tenth of a step. The same method
without a new ingredient should not reach 162.

## 6. The "one-hit" criterion behind the 158 and 156 claims (14 December 2026)

Sources read: the Glazer / GPT-6.3 Astra manuscript for 158 (repository `elliotglazer/astra-6-3-math`,
commit 83f91d4, TeX sources) and Jihao Liu's 156 paper (13 December). Both are **explicitly
conditional** in the versions read here (Liu's version 6 of 15 December states 156 without a
hypothesis, using Young's theorem as published; see 8i). Nothing below is a proof; the model in 6c is ours.

### 6a. The criterion

Let r(n) count the primes among n + h_i. If D ≥ 0 and D ≥ H pointwise and Σ_n ω(n)(r(n)H(n) − D(n)) > 0
for a nonnegative weight ω, then some n has r(n) ≥ 2. In the 158 manuscript, with F a long divisor sum
(total exponent ≤ 0.2866), U a short one (≤ 0.2622), R = F − U, masked parts B, C, G = F − B, Z = U − C
and V any real function of n:

- H = 2GZ − Z² (= G² − (G − Z)²), the score at a prime hit;
- D = (G − VR)² + (VF − (C − B))² + B²;
- D − H = (VF − (G − Z))² + (VR + B)² + (C − B)², an identity (we checked it numerically).

V is a "multiplier": a constant plus truncated Möbius sums ("probes") on single positions and products
on pairs, of exponent ≤ 0.186, so each square in D has length ≤ x^0.4726. Liu generalises D to a
positive-definite quadratic form in the 98 products FΦ_α, RΦ_α (Φ_α = products of up to five probes,
exponent ≤ 0.213, total 2(0.2866 + 0.213) = 0.9992 < 1), certified by exact pivots.

Which side needs what:

- **Integer side (D).** Only counting integers in progressions of modulus below x. No distribution
  estimate for primes, no Bombieri–Vinogradov, no Young. All of the quoted multiplier gain
  (9600 millionths in the 158 manuscript; ‖F‖² − D₀ ≈ 45000 millionths in Liu) is computed here.
- **Prime side (H).** The short square Z² and the mixed product GZ at primes. The free range needs
  level 0.525858; beyond it the mixed term is paid for through signed identities on "rows" up to
  level 0.54122, which use the manuscripts' own new estimates (bilinear B, one-smooth L, ternary T,
  ordinary O). The Young hybrid large sieve (7.5) enters only through the alternative ternary estimate:
  rows S74–S81 in the 158 manuscript; rows S74–S81 **and** C1–C3 in Liu's.

### 6b. Soundness

The pointwise logic is valid, and the criterion is never logically stronger than the classical one with
the nonnegative weight D: rH − D ≤ (r − 1)D. What it buys is computability: D may be a sum of squares of
sieves almost as long as x^{1/2}, far longer than anything that can be evaluated at primes, while at
primes only the minorant H ≤ D is needed. So the gain is not a free lunch, and its size (about 10% of
‖R‖²) is not implausible. The catch is elsewhere:

1. The quoted "gain" is not intrinsic. With a constant multiplier the criterion is exactly the standard
   signed minorant W² ≥ 2WU − U² after the substitution W = αF + βU (see 6c), so part of any reported
   gain is a reparametrisation of the trial. Only the n-dependent part of V is new.
2. The prime side pays about 8.5% of the norm in shell prices (Liu, Table 1: ‖√π EU‖² = 1.135 against
   2⟨EF, EU⟩ = 2.0945) and the final margins are 245.6 (158) and 71.4 (156) millionths. Liu notes that
   a change in the price of one group of rectangles can exceed the margin.
3. The distribution estimates are new, long and unrefereed, and the 158 authors themselves list open
   doubts (Y1–Y7) about the proof of Young's theorem.
4. The numerical certificates are 34- and 35-dimensional enclosures partly in native floating point.
   We did not rerun them.
5. Liu's larger margin (206.9 millionths) also assumes a character-sum bound (7.4) derived from a
   claimed proof of GRH for Dirichlet L-functions; Theorem 1.1 itself avoids it.

### 6c. Our model

[`scripts/onehit_model.py`](scripts/onehit_model.py) puts the criterion on the Maynard–Tao simplex:
F on (1+ε)·R_k, U on (1−ε)·R_k, so every prime-side product has modulus ≤ x^θ for a level θ
(θ = 1/2 is Bombieri–Vinogradov) and the criterion is value > 2/θ. Exact rational Gram matrices,
degree 10, ε = 1/40 ([`data/onehit_model.txt`](data/onehit_model.txt)):

| k | plain M_k | Polymath M_{k,ε} | common-U minorant, D = F² | D = (αF+βU)², α = 0.9 | two squares, constant V = 0.1 |
|---|---|---|---|---|---|
| 35 | 3.5639 | 3.6201 | 3.6156 | 3.6151 | 3.6148 |
| 36 | 3.5840 | 3.6395 | 3.6349 | 3.6344 | 3.6341 |
| 37 | 3.6033 | 3.6580 | 3.6533 | 3.6528 | 3.6525 |

**A constant multiplier gains nothing.** For α² + 2αβ = 1 the quotient [2J(F,U) − J(U,U)]/‖αF+βU‖²
equals [2J(W,U') − J(U',U')]/‖W‖² with W = αF + βU, U' = U/α, so its supremum is that of the plain
signed minorant; the table agrees to the accuracy of the basis. The model cannot represent an
n-dependent V (that needs the one- and two-probe kernels of the 158 manuscript, §13), so **we have no
independent estimate of the n-dependent gain**.

### 6d. What survives unconditionally

- Dropping Young costs the S-family its top eight rows (levels 0.5319–0.5325) in the 158 route and
  additionally C1–C3 in the 156 route. With margins of 0.025% and 0.007% neither claim can be expected
  to survive as it stands. This is our inference; no Young-free certificate exists.
- One step in k is worth 0.61% (37 → 36), 0.64% (36 → 35) and 0.66% (35 → 34). A Young-free rerun of the
  158 construction at k = 36 would have about 0.6% of slack to absorb the lost rows, against 8.5% paid
  in total. So **162 is the plausible target of this route without Young, 158 is doubtful, 156 is not
  supported**. This is a heuristic, and "unconditional" would still rest on the manuscripts' own
  unrefereed estimates B, L, T (direct case) and O.
- With refereed inputs only (Bombieri–Vinogradov and Polymath8a), the best bound remains 246.

What we could certify ourselves: the tuple and pointwise identities (done), the integer-side
quadratic forms (elementary, but a 35-dimensional computation), and the price recurrence of the 158
manuscript with rows S74–S81 removed. Not the distribution estimates.

## 7. Measuring the n-dependent multiplier, and where 162 stands (15 December 2026)

### 7a. The model and its validation

[`notes/onehit_probe_derivation.md`](notes/onehit_probe_derivation.md) derives, in the Maynard–Tao
limit, the integer-side integrals for a multiplier V = c + a·Σ_i L_i with one-position probes
L_i(n) = Σ_{d | n+h_i} μ(d)(1 − log d/(ρ log R))_+. [`scripts/onehit_probe.py`](scripts/onehit_probe.py)
evaluates them and optimises the criterion over the trial and over all admissible quadratic forms D.
Assumptions: lengths in units of log R, R = x^{θ/2}; the primes have level θ for all moduli; F and U
are functions of the total only, on totals ≤ 1+ε and ≤ 1−ε; each square in D has length
1 + ε + ρ < 1/θ.

Validation of the kernels:

- **Positivity.** The Gram matrix of {F, U, LF, LU} is positive definite in every case tried; with the
  same-position derivative term removed it is not.
- **Limits.** As ρ → 0 the forms tend to the constant-multiplier ones and the gain tends to 0.
- **Actual integers, k = 1** ([`data/probe_validate_k1.txt`](data/probe_validate_k1.txt)): at x = 10^18,
  measured/predicted is 1.006–1.008 for one probe and 0.986–0.990 for two probes at one position.
- **Actual integers, k = 2** ([`data/probe_validate_k2.txt`](data/probe_validate_k2.txt)): consistent,
  but the resolution is only about 3%.

So the kernels are validated to about 1–2% at one position and structurally by positivity; the
assembly over 36 positions is checked only by positivity.

### 7b. The measured gain

k = 36, ρ = 0.15, five basis functions each ([`data/onehit_probe.txt`](data/onehit_probe.txt)).
"Constant V" is the standard signed minorant (the right baseline: see the notes, §4).

| ε | 0.0125 | 0.0175 | 0.02 | 0.025 | 0.03 | 0.0375 | 0.05 |
|---|---|---|---|---|---|---|---|
| constant V | 3.11315 | **3.11588** | 3.11532 | 3.11101 | 3.10374 | 3.08896 | 3.05626 |
| with the probe | 3.11398 | 3.11898 | 3.12030 | **3.12109** | 3.12044 | 3.11775 | 3.10793 |

Best against best, the n-dependent multiplier gains **about 1700 millionths (0.17%)**. At a fixed ε the
apparent gain is anything from 270 to 17000 millionths, because the probe lets F reach further than is
optimal without it; quoting a fixed-trial figure overstates the effect. At ε = 0.025 the gain is 3060,
3240 and 3410 millionths for k = 35, 36, 37, and it falls slowly as the basis grows (4060, 3360, 3240,
2950 for 3 to 6 functions at k = 36). A second probe length added almost nothing.

This is one probe type in a restricted trial class (functions of the total; baseline 3.12 against
3.65 for the full symmetric class), without pair probes and without the fragment cap. It shows that
the effect is real and of order 0.2–0.3%, about a third of one step in k (0.61%). It neither confirms
nor refutes the 9600 millionths of the 158 manuscript, which uses nine probe bands and pair probes on
a much richer trial.

### 7c. The 158 price recurrence without the Young rows

[`scripts/glazer_prices.py`](scripts/glazer_prices.py) decodes Table W of the 158 manuscript and
reruns its integer price recurrence; it reproduces all four printed checksums exactly. Removing rows
S74–S81 (the only place the hybrid large sieve enters), with a crude re-allocation of the shares,
raises the excess inner price 1/p − 1 by 11–24% on shells 3000–3140 and by 40–100% on shells
3160–3175 ([`data/glazer_prices.txt`](data/glazer_prices.txt)). Converting this into a margin needs the
shell masses of the erased short array. Section 8 computes them: the paid part of the inner cost is
0.44% of the norm, and removing the rows costs about 770 millionths at k = 35.

### 7d. Where 162 stands

| | Without GRH | Assuming GRH for Dirichlet L-functions |
|---|---|---|
| Refereed inputs only | 246 | 246 (GRH gives level 1/2, no more than Bombieri–Vinogradov) |
| 168 paper's inputs (no Young) | 168 claimed, surplus 596 millionths; k = 36 needs about 5500 more | same |
| 158 route with Young assumed | 158 claimed (margin 245.6), 156 claimed (71.4) | 156 margin becomes 206.9, also using two lemmas of Liu's 160 paper |
| 158 route without Young | see section 8: removing the rows costs about 770 millionths; the k = 35 ledger is negative (−400 to −600), the k = 36 ledger is positive (about +5700 of the norm), conditional and in double precision | same: GRH does not replace the hybrid large sieve |

What GRH buys: Liu's character-sum bound (7.4), hence cheaper prices on the last two rows (135.5
millionths at k = 34). It does not imply Young's large sieve, which is a mean-value bound for
arbitrary coefficients, and it does not give the estimates B, L, T, O beyond level 1/2.

A k = 36 argument for 162 would use the tuple {0, 2, 6, …, 156, 158, 162} (the 158 tuple plus 162,
admissible, checked) and needs: the bilinear, one-smooth, direct ternary and ordinary estimates of
the 158 manuscript; a new 36-position trial with rows P, S1–S73, C1–C5; re-optimised shares; and a
36-dimensional numerical certificate. Section 8 evaluates the ledger for this case.

## 8. The prime-side functional evaluated: 162 on the 158 route without Young (15 December 2026)

Everything here rests on the 158 manuscript's analytic chapters, which we have not verified and
which are not refereed. Nothing in this section is a proof of a bound on prime gaps.

### 8a. The evaluator and the gate (computed and reproduced)

`scripts/glazer_pfu.py` evaluates P(F,U) − ‖F‖² = 2⟨EF,EU⟩ − ‖√q·EF‖² − ‖EU/√p‖² − ‖F‖² on the
capped harmonic measure for the manuscript's product-form trial, following the recipe of its
chapter "The comparison before the common restriction" (Laplace inversion of the density of the sum
of k site totals, one erased site). It is an independent double-precision implementation; the
manuscript's code was not run. At k = 35 with the manuscript's prices (`data/glazer_pfu_gate.txt`):

| quantity | ours | manuscript |
|---|---|---|
| A₀₀(0) | 1.00002630904538 | 1.00002630904538 |
| ∫q, ∫1/p | .1720149714204241, .3241491752221599 | .1720149714204241, .3241491752221598 |
| ‖F‖² | .999841951705330 | .999841951705476 |
| 2⟨EF,EU⟩ | 2.012994362800651 | 2.012994362800713 |
| ‖√q·EF‖² | .004432511121072 | .004432511121075 |
| ‖EU/√p‖² | 1.017585934515299 | 1.017585934515339 |
| P(F,U) − ‖F‖² | −.00886603454105 | −.00886603454118 |

All four integrals agree to about 10⁻¹³, far inside the manuscript's stated radii; the number of
integration pieces (3806) also matches. The gate passes.

### 8b. Without the Young rows (computed, given the manuscript's pricing rules)

Prices from `scripts/glazer_prices.py` with rows S74–S81 removed and the crude per-prefix share
re-allocation; profiles as printed. In millionths, (P − ‖F‖²)/‖F‖²:

| | manuscript prices | no rows S74–S81 | change |
|---|---|---|---|
| k = 35, printed profiles | −8867.4 | −9640.1 | −772.6 |
| k = 36, same profiles on 36 sites (‖F‖² = .934) | −3223.6 | −4103.3 | −879.7 |
| k = 35, profiles re-optimised on the same knots | −6317.7 | −7074.8 | −757.1 |
| k = 36, profiles re-optimised on the same knots | +49.6 | −716.8 | −766.5 |

The paid part of the inner cost, ‖EU/√p‖² − ‖EU‖², is 4425 millionths at k = 35 and rises to 5198
without the Young rows. (An earlier heuristic in this README put the loss near 10000; it used 8.5%
for the paid part instead of 0.44% and has been removed.) With the
shares exactly as printed, the Young-free prices are infinite on shells 3182–3186, where EU is not
zero, so only the re-allocated variant is usable. A better re-allocation can only move the
Young-free numbers towards the manuscript-price column.

`scripts/glazer_pfu_opt.py` builds the quadratic forms in the knot values (it reproduces the printed
profiles' value) and solves for the best profiles. The re-optimised rows are computed, but the
manuscript's multiplier gain and mask loss were computed for the printed profiles only, so those
rows cannot be put into its ledger.

### 8c. The multiplier gain and the mask loss: gates (computed and reproduced)

`scripts/glazer_marked_site.py` and `scripts/glazer_marked.py` evaluate the multiplier gain
Q = 2M(F,R) − (26/25)N(F,F) − (14/13)N(R,R) from the manuscript's recipe (local kernels with one
and two probes and the fragment cap, Laplace inversion in the mean total, convolution in the
displacement on cells of width .001). `scripts/glazer_mask.py` evaluates the mask loss from its
recipe (slab coverings for the removed mass, the erased-coordinate bound, the operator constants).
Both are independent double-precision implementations. At k = 35
(`data/glazer_marked_gate.txt`, `data/glazer_mask_gate.txt`):

| quantity | ours | manuscript |
|---|---|---|
| M(F,R) | .00995429787403 | .00995429787405 |
| N(F,F) | .00732249973744 | .00732249973749 |
| N(R,R) | .00237086570027 | .00237086570029 |
| Q, finite contraction | .009739956036 | .009739956036 |
| slab sums FI, UI, JI, FO (millionths) | 5.5852844, 10.861970, 2.5201472, 5.1547696 | the same, to all printed digits |
| sup of the erased coefficients, F and U | 4.17836367, 2.02203628 | 4.17836410, 2.02203633 |
| S_F, S_U (millionths) | 21.377, .4066 | < 21.381 + .020, < .4061 + .005 |
| D_q, D_p, D_1 | 1.215277778, 1.49805, 1.04893 | 1.215277778, 1.499895, 1.05 |
| mask loss (millionths) | 486.44 | < 487.386 |

The three contractions agree to 5·10⁻¹⁴. The manuscript's 9600 is this Q less an error allowance of
130 and rounding. The twelve block values of the erased-coordinate bound are each about .001 below
the printed ones, which include its error allowances; D_p and D_1 differ because the manuscript
rounds log 2 and log 35 upwards. The mask loss is the manuscript's chain of upper bounds, not the
exact masked integral. Both gates pass.

### 8d. The full ledger at 36 sites (computed; conditional)

The 36 positions are the 158 tuple and 162. Profiles and multiplier coefficients are as printed,
with 35 replaced by 36 in every formula (c* = .282921404230). Prices are the Young-free ones of 8b.
In millionths (`data/glazer_ledger.txt`):

| | k = 35, manuscript prices | k = 35, no rows S74–S81 | k = 36, manuscript prices | k = 36, no rows S74–S81 |
|---|---|---|---|---|
| ‖F‖² | .999842 | .999842 | .934023 | .934023 |
| P(F,U) − ‖F‖² | −8866.0 | −9638.5 | −3010.9 | −3832.6 |
| multiplier gain Q | +9740.0 | +9740.0 | +9639.8 | +9639.8 |
| mask loss | −486.4 | −693.1 (−507.5) | −330.0 | −473.7 (−344.8) |
| total | +387.5 | −591.7 (−406.1) | +6298.8 | +5333.5 (+5462.4) |
| total / ‖F‖² | +387.5 | −591.8 (−406.2) | +6743.8 | +5710.3 (+5848.3) |

The values in brackets take the maximum in D_p only over the shells that meet the support of U;
the crude share re-allocation makes 1/p very large on shells 3183–3189, where the erased U
vanishes, and D_p rises from 1.5 to 20.8 (3.2 with the restriction). The multiplier value is
unchanged to 12 digits when the frequencies are cut at 127 instead of 191. Re-scaling the multiplier
by four parameters (constant, the two coefficient vectors, and the cross term; same bands, so the
pointwise inequalities D ≥ 0 and D ≥ H and the length budgets are untouched) raises Q by 308 at
k = 35 and by 125 at k = 36; this is not used in the table.

So with every line computed by us: k = 35 without the Young rows is negative for the printed trial,
and k = 36 without them is positive by about 5700 millionths of the norm. This is a conditional
numerical ledger in double precision. It is not a proof of H₁ ≤ 162.

### 8e. Where the number of sites enters

| place | k-dependent condition | at k = 36 |
|---|---|---|
| tuple | admissible | holds (checked by computer for the 36 positions) |
| normalisation | C₀ = x/(W·B₀ᵏ); a hit has the same scale | algebraic identity, holds |
| arithmetic and costs chapters | owner factor (k−1)^ω, products ∏(1 + k/(p−1)) ≪ B₀ᵏ, O_k(p⁻²) local errors | constants only; no numerical threshold; not re-derived line by line |
| multiplier | support budget Y + 2(.093) = .4726 ≤ .4728; each probe below the cap .14825 | does not involve k; holds |
| multiplier | c*, b_L and the orbit counts k, k(k−1), … | explicit in k; used with k = 36 |
| multiplier | displacement range 4(.093) + .222 < 1.024 | does not involve k; holds |
| prime-side integral | densities for K = k−1, k; Y < 1 (period) and Y < 2(.14825) | hold |
| slabs | rounded labels below Y/δ + k < 1024 | 610 < 1024, holds |
| erased-coordinate bound | weight 1/(L − s + (k−1)x), Cauchy constant kL, step majorant | recomputed: steps (14, 14, 25, 24, 23, 3)/1000 |
| operator constants | D₁ = kY·log k/(k−1), D_q, D_p with k and k−2 | recomputed: 1.0564, 1.25, 20.8 (3.2 restricted) |
| mask thresholds, cap, levels, rows, price recurrence | none | unchanged |
| error allowances | tables behind the 130 millionths in Q and the radii of the numerical propositions | recomputed for k = 36, see 8h: prime side and mask chain are now certified; the multiplier allowance is 74 millionths in place of 130 |
| multiplier, per-site coefficients | Σ\|f_j\| < 3.23, Σ a_j\|f_j\| < .136 and the mass bounds (.30, .25, .125, .175, .15) of `kernel:mass` | the linear part contains (k−1)h₀H, so these move: 3.2471, .13905, and (.2955, .2441, .1226, .1798, .1485). The bound .175 for E fails as printed and is replaced by .1798; the constant 10.44 in `marked:ellipse` becomes 10.55 |
| row cost constants | the constants in A_l, J_l and d_i of the costs chapter | checked (`notes/young_free_rows.md`): no hidden k. They are statements about the simplex of prime exponents and Lemma `costs:ordinary`; the values d₁…d₆ are taken from the manuscript, not recomputed |

No condition fails. One printed constant (the mass bound for E) has to be enlarged at 36 sites.

### 8f. What "H₁ ≤ 162" would follow from

By label in the 158 manuscript (commit 83f91d4), each with 36 positions in place of 35:

1. The one-hit criterion (Proposition `intro:criterion`); elementary.
2. Arithmetic chapter: Lemmas `arithmetic:ordinary`, `arithmetic:padding`, `arithmetic:split`,
   `arithmetic:allocation` and Proposition `arithmetic:law`.
3. Local chapter: Lemmas `local:box`, `local:incidence`, `local:four`, `local:periods` and
   Corollary `local:refined`.
4. Estimate B: Lemma `bilinear:sieve`, Propositions `bilinear:below` and `bilinear:terminal`.
5. Estimates L and O: Proposition `smooth:terminal`.
6. Estimate T (Proposition `ternary:prop`, Lemma `ternary:sieve`) only on rows P, S1–S73 and
   C1–C3, where the manuscript uses its direct argument.
7. Proposition `signed:null`, Lemma `costs:ordinary` and the comparison and prices chapters, with
   rows S74–S81 removed. Our rule for the removed rows (those shells are priced by the C1 identity
   alone) has now been checked line by line against those chapters (8h, `notes/young_free_rows.md`):
   it is the alternative the manuscript itself states for each S row, and the re-allocated shares
   meet every constraint placed on shares. This is a check of consistency with the manuscript's
   own argument, not a verification of that argument.
8. Proposition `probes:law` for the multiplier.
9. The four numerical propositions (`unmarked:bound`, `slabs:bounds`, `virtual:bounds`,
   `marked:bound`) restated for 36 sites and the Young-free prices, with the values of 8d.
10. The prime number theorem and Mertens' estimates.

Not used: the hybrid sieve hypothesis (`hybrid:young`), Lemma `hybrid:reduction` and Proposition
`hybrid:fourth`.

Items 2–8 are unrefereed and we have not verified them. For item 9, three of the four numerical
propositions are certified in ball arithmetic at k = 36 (8h), and the fourth, `marked:bound`
(the multiplier gain Q), by Arb tables plus double arithmetic with a-priori rounding bounds (8i).
So the numerical side of the ledger is certified, given the manuscript's formulas. What is still
missing for a proof is a line-by-line check of items 2–8 with 36 positions.

### 8g. GRH and the hybrid step

No, as the argument stands. In the application (manuscript chapter "Three smooth variables and the
determinant switch", subsection "Keeping the short variables together") the weights a(m,m′) contain
"the two α weights", and α(m) is "arbitrary of size x^o(1)" in the lemma they come from. GRH gives
cancellation in character sums with smooth or multiplicative coefficients, not with arbitrary ones,
so it cannot replace the fourth-moment step there. On the k = 36 ledger above the step is not
needed.

### 8h. Rigorous enclosures at 36 sites, and the removed rows checked (15 December 2026)

**Status when this subsection was written: two of the three ledger lines certified, the multiplier
line not. The multiplier line is certified in 8i. This is still not a proof of H₁ ≤ 162: the
analytic chapters remain assumed and unverified.**

*The removed rows.* `notes/young_free_rows.md` goes through the comparison, prices, signed, costs
and ternary chapters by label. Findings: the hybrid hypothesis enters only through the alternative
conditions of Estimate T on rows S74–S81. The manuscript itself states that each S row may use the
C1 identity instead. With those rows removed, every step of `comparison:squares` goes through with
α_i = 0 and w_j = 0 for j ≥ 74; the prices are V = d₁/w* on those shells and the suffix sums stop
at 73. That is the rule used in 8b, so no price changes. The share constraints (non-negative, sum
at most one, w* > 0, w₇₃ > 0) hold for the re-allocated shares in all 282 records and are now
asserted in `scripts/glazer_prices.py`. No other row's cost or admissibility depends on S74–S81.

*Certified inequalities* (python-flint / Arb balls at 110 bits, exact rationals for the data;
k = 36, Young-free re-allocated prices, printed profiles):

| inequality | certified value | double precision | file |
|---|---|---|---|
| P(F,U) − ‖F‖² > | −.00383260023 | −.00383257693 | `data/cert_pfu_k36_noyoung_reopt.txt` |
| ‖F‖² < | .93402289297 | .93402286968 | same |
| mask loss < | .00047387425 | .00047368 | `data/cert_mask_k36_noyoung_reopt.txt` |
| m, n, j < (millionths) | 7.17581, 7.35260, 5.30807 | 7.1730, 7.3498, 5.3053 | same |
| S_F, S_U < (millionths) | 13.88022, .45158 | 13.8793, .4513 | same |

The first restates `unmarked:bound`. Its error terms, recomputed rather than borrowed: one-site
quadrature and Fourier inversion 1.4·10⁻¹² per density entry, final quadrature 8.6·10⁻¹³, and
2.3·10⁻⁸ for replacing the true densities by the truncated inversion. The mask line restates
`slabs:bounds` and `virtual:bounds` with the operator constants of `prices:operators`
(D₁ ≤ 1.056380429, D_q = 1.25, D_p ≤ 20.765035090, the unrestricted value) and the loss formula of
the conclusion. At k = 35 with the manuscript's prices the prime-side script reproduces its bound
and the mask script reproduces its total loss and four slab sums (its m, n, j bounds are valid but
slightly weaker than the printed ones, see 8j):
P(F,U) − ‖F‖² > −.00886604580 (manuscript: > −.008867, `data/cert_pfu_k35_ms.txt`) and mask loss
< 487.064 millionths (manuscript: < 487.386, `data/cert_mask_k35_ms.txt`).

Together: **total > Q − .00430647448**, so the ledger is positive as soon as Q > .0043065.

*The multiplier gain (superseded by 8i).* Q = .009639795797 at k = 36 is a numpy double-precision
value (8c, 8d). The same program reproduces the manuscript's three certified contractions at
k = 35 to 5·10⁻¹⁴, and the k = 36 value differs from that run only in the backgrounds and scalar
counts; this is evidence, not an enclosure. What was made rigorous is the error allowance that
`marked:bound` adds to the finite contraction (`scripts/cert_marked_allow.py`,
`data/cert_marked_allow_k36.txt`, gate `data/cert_marked_allow_k35.txt`):

| term | k = 35, manuscript | k = 35, ours | k = 36 |
|---|---|---|---|
| frequency tail 192 ≤ ν ≤ 800 | < .0000163 | < .0000112 | < .0000041 |
| inversion error | < .0000011 | < .0000004 | < .0000004 |
| arithmetic and discretisation of the manuscript's 53-bit procedure | < .000101 | < .0000743 | < .0000696 |
| total | < .000130 | < .0000857 | < .0000739 |

The tail and inversion costs are certified given `kernel:mass` and `kernel:wiener` (with the mass
bounds recomputed for 36 sites, 8e). The third row runs the manuscript's recurrence `marked:prod`
on its printed local table; it bounds the rounding of the manuscript's procedure, not of our numpy
program, and the local table itself is taken from the manuscript. Our background sums W_m, T′_m
agree with the manuscript's table when the modulus is replaced by |Re| + |Im| as it does.

If the double-precision Q is accepted with the allowance, Q > .0095659 and the total exceeds
.0052594, that is 5630 millionths of ‖F‖². The required Q is less than half the computed one.

A full certificate of Q is in 8i.

### 8i. The multiplier gain certified, and the combined statement (15 December 2026)

**Certified:** for k = 36, the printed profiles and the printed multiplier coefficients,

    Q = 2M(F,R) − (26/25)N(F,F) − (14/13)N(R,R) > .0095258029

(`data/cert_q_k36_nu191.txt`; the finite contraction is .00963979579663 and the total error is
below .000114). Here M and N are the orbit polynomials `probes:orbits` with 36 sites paired with
the tests `kernel:test`. The inequality is certified given these statements of the manuscript,
which are analytic and not verified by us: the kernel formulas of the chapter `kernel`
(`kernel:jumps`, `kernel:cap`), the orbit polynomials `probes:orbits`, the density inversion
`unmarked:inverse`, the mass bounds `kernel:mass` (with the constants recomputed for 36 sites:
.29548, .24402, .12259, .17975, .14845, so the enlarged bound for E is the one used) and the
Wiener bound `kernel:wiener`.

Method (`scripts/cert_q_site.py`, about 2.5 min; `scripts/cert_q.py`, about 4.5 min). The
discretisation is the manuscript's (cells of .001, Legendre orders 0–11, cyclic transform of length
1024, frequencies ν ≤ 191), but every truncation is bounded from the computed data instead of by
a recurrence on printed tables. All transcendental values come from Arb tables on one-dimensional
grids. The long sums are IEEE double with the standard bound γ_n·Σ|terms|, valid for any
summation order, so the BLAS matrix products are covered. This is not pure ball arithmetic.

| error source | bound at k = 36 | at k = 35 |
|---|---|---|
| site arrays (quadrature in t on complex discs, interpolation in the cell on a Bernstein ellipse, dropped orders 12–19, rounding), propagated through the products with dropped orders 12–23 and rounding; cost by `kernel:wiener` | 9.1·10⁻⁶ | 9.7·10⁻⁶ |
| transforms and final sums | 3.3·10⁻⁷ | 3.6·10⁻⁷ |
| test moments, numerical | 2.5·10⁻⁷ | 2.7·10⁻⁷ |
| profile knots moved to the mesh (5.225·10⁻¹⁶; sup-norm error of the tests times `kernel:mass`) | 1.00·10⁻⁴ | 1.07·10⁻⁴ |
| frequencies 191 < ν ≤ 800 | 4.0·10⁻⁶ | 1.1·10⁻⁵ |
| Fourier inversion | 3.2·10⁻⁷ | 3.1·10⁻⁷ |
| total | 1.14·10⁻⁴ | 1.29·10⁻⁴ |

Gate (`data/cert_q_k35_nu191.txt`): at k = 35 the same program gives M(F,R), N(F,F), N(R,R) within
6.6·10⁻¹⁵, 3.6·10⁻¹⁶ and 3.2·10⁻¹⁵ of the manuscript's certified centres, and Q > .0096112599
(manuscript: > .009600). The site arrays are integrated over the region x + y ≤ .5735, which
contains every label ≤ Y and lies inside the manuscript's region, so `kernel:mass` applies.

Caveats. The two scripts are new and have had no independent review. The rounding model assumes
IEEE double arithmetic in numpy and the BLAS. numpy's `exp` is used only inside error majorants,
with an allowance of 10⁻¹² relative.

**Combined statement at k = 36 without the rows S74–S81.** With the three certified inequalities
(8h and this subsection),

    P(F,U) − ‖F‖² + Q − mask loss > −.0038326003 + .0095258029 − .0004738743 = .0052193283 > 0,

which is more than 5588 millionths of ‖F‖² (‖F‖² < .9340228930). By the one-hit criterion
`intro:criterion` this gives H₁ ≤ 162 **if** the analytic statements listed in 8f hold with 36
positions. Those statements are unrefereed and we have not verified them, so this is a certified
numerical ledger, not a proof.

**Position relative to the 158 and 156 claims.** Version 6 of Liu's paper (15 December 2026) states
liminf ≤ 156 without a hypothesis. It uses the four distribution estimates of the 158 manuscript
and says that the rational large sieve inequality needed in one case of the fourth follows from
Young's published theorem (its Lemma 2.8); it also says the 158 manuscript now deduces that
inequality from Young's theorem. We have not checked that deduction; our copy of the 158 manuscript
(commit 83f91d4) states the inequality as a hypothesis. Both 158 and 156 use it. The ledger above
uses neither Young's theorem nor the hybrid sieve inequality: on this route, 162 with 36 positions
is the best value we know that avoids that input altogether.

### 8j. Independent review, analytic audit and Lean check (15 December 2026)

Three follow-ups. The first two were done by reviewers that had not written the code or notes
under review.

**Review of the certificate programs** (test scripts and outputs in [`review/`](review)). No error
was found that changes a certified number or can affect the sign of the total. All scripts were
re-run with identical output. Independent tests: a Monte Carlo evaluation of the prime-side
integrals that samples the product measure directly (6·10⁷ samples; P − ‖F‖² = −.003909 ± .000068
against the certified −.003833 at k = 36, and −.008747 ± .000123 against −.008866 at k = 35); a
300-bit recomputation of the prices from the comparison chapter; a 30-digit brute-force check of
the one-probe site arrays (difference 4.8·10⁻¹⁹); perturbation and mutation tests. Every place
where k enters was checked against the TeX; one more printed constant fails at 36 sites with the
Young-free prices (K_U = 2.1 in `virtual:tiny`, the sup is 2.2205) and the mask script already
takes the larger value. Defects found and fixed here:

1. A non-finite ball returned by a worker would have been read back as exactly zero
   (`mid_rad_10exp`). This did not occur in any committed run; `cert_pfu.py` and `cert_mask.py`
   now assert finiteness.
2. The k = 35 gate of `cert_q.py` was only printed; it is now asserted (centres within 10⁻¹¹).
3. 8h overstated the mask gate (corrected above): at k = 35 our m, n, j bounds (10.77709,
   10.89901, 7.71195 millionths) exceed the printed 10.77, 10.891, 7.704 because the small-cut
   term uses a coarser grid. Valid, weaker; no effect at k = 36.

Rigor of the three lines, as the reviewer words it: the prime side and the mask loss are certified
in ball arithmetic. The multiplier gain is certified **modulo** the IEEE/BLAS rounding model and
several majorant constants that are hard-coded in `cert_q_site.py` and `cert_q.py` rather than
derived in code (sup constants, Gauss rules treated as exact within 10⁻¹², Arb radii dropped at
the 10⁻²¹ level). The reviewer checked each by hand and found them true with slack; their combined
effect is far below 10⁻⁵ against a margin of .0052. About 92% of the Q error budget rests on the
manuscript's mass rule `kernel:mass`; the sign survives if that rule were low by a factor 2.6.
One small deviation from the manuscript: the literal constraint w₈₁·w* > 0 of `comparison:squares`
is replaced by w₇₃ > 0, which is what the argument needs once rows 74–81 are zero.

**Audit of the analytic chapters at 36 positions**
([`notes/analytic_audit_k36.md`](notes/analytic_audit_k36.md)). Findings:

- *Carry-over to 36 positions: holds.* In the arithmetic, local, bilinear, smooth, ternary, signed,
  costs, comparison and probes chapters k never enters an inequality with a threshold; Y, the cap,
  the shells, the row table, the terminal bands and every exponent budget are k-free, and the four
  distribution estimates are stated without reference to k.
- *Young's theorem is avoided: confirmed.* The hybrid chapter feeds only the alternative case of
  the ternary estimate. With rows S74–S81 removed, the fallback to the C1 identity needs the
  bilinear estimate (margin 30), the one-smooth estimate (margin .005248) and the direct ternary
  estimate (margins 4879, 9752) on C1. The direct ternary window is empty from S74 on, so those
  rows cannot be rescued without the hybrid sieve.
- *The Young-free fallback must use the manuscript's C-row data.* Liu's C rows use different
  short-block cutoffs and need the Young alternative on C1–C3.
- *Truth of the hypotheses: not established.* The manuscript's external inputs are refereed
  (Deligne, Katz, and classical results), but the four estimates rest on its own new proofs. Liu's
  version 6 quotes them and does not re-derive them, so it is not an independent check. The
  one-smooth and ordinary estimates and the norm-only part of the bilinear estimate could be
  followed down to Deligne's bounds. **The two weakest links are Lemma `ternary:sieve`** (about
  900 lines, a new "determinant switch", used with margins of 553 and 847 millionths on S73 and
  C2; for μ > 0 it claims level 4/7 − 2μ/7 where Polymath8a's Type III estimate gives
  4/7 − 3μ/7, from memory of that paper) **and Lemma `local:four`** behind the two-period bilinear
  estimate. Neither has been verified by anyone independent, and we could only check them for
  consistency. The printed cost constants d₁…d₆ and C-row tables were not recomputed.

**Lean** ([`../BoundedGaps162`](../BoundedGaps162)). The final real arithmetic of the three ledger
lines and the total is checked in `Ledger.lean`, with the certificate outputs as hypotheses; the
elementary logic (admissible tuple, one-hit criterion, passage to consecutive primes) is in the
other files. The quantities are not defined in Lean.

**Where this leaves the statement.** "If the 158 manuscript's statements hold with 36 positions,
then H₁ ≤ 162 without Young's theorem" now has: the numerical ledger certified as described, the
programs independently reviewed, the carry-over to 36 positions and the avoidance of Young checked
by reading, and the final arithmetic in Lean. What is still missing is exactly a verification of
the manuscript's own new lemmas, above all `ternary:sieve` and `local:four`. This is not a proof.

## Reproducing

```
pip install mpmath
python3 scripts/maynard_mk.py 105 11        # M_105 >= 4.0021 (about 4 s)
python3 scripts/mk_table.py 11 30,38,50     # several k at once
python3 scripts/admissible.py 36 40 20000   # narrow admissible tuples
pip install python-flint
python3 scripts/mk_sym.py 37 14 0            # certified M_37 >= 3.6498 (about 40 s)
python3 scripts/onehit_model.py 36 10 1/40   # one-hit model (about 8 min)
pip install scipy numpy
python3 scripts/onehit_probe.py 36 0.025 0.15 5      # probe multiplier (about 8 min)
python3 scripts/probe_validate.py 0.3 0.2 20000000 1e12,1e18
python3 scripts/glazer_prices.py path/to/data.tex   # needs the 158 manuscript's data appendix
python3 scripts/glazer_pfu.py path/to/data.tex 35 ms             # the gate (about 30 s)
python3 scripts/glazer_pfu_opt.py path/to/data.tex 36 noyoung_reopt  # forms and re-optimised profiles
python3 scripts/glazer_marked_site.py outdir                        # one-site kernel arrays (about 30 s, 1 GB)
python3 scripts/glazer_marked.py path/to/data.tex outdir 36         # multiplier gain (about 8 min)
python3 scripts/glazer_mask.py path/to/data.tex 36 noyoung_reopt    # mask loss (about 1 min)
python3 scripts/cert_pfu.py path/to/data.tex 36 noyoung_reopt 4     # certified prime side (about 1 min)
python3 scripts/cert_mask.py path/to/data.tex 36 noyoung_reopt 4    # certified mask loss (about 7 min)
python3 scripts/cert_marked_allow.py path/to/data.tex 36            # multiplier error allowance (about 1 min)
python3 scripts/cert_q_site.py outdir 191                            # certified site arrays (about 2.5 min, 1 GB)
python3 scripts/cert_q.py path/to/data.tex outdir 35 191             # gate against the manuscript (about 4.5 min)
python3 scripts/cert_q.py path/to/data.tex outdir 36 191             # certified Q at 36 sites
```
