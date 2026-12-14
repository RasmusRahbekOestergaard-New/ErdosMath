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

## Reproducing

```
pip install mpmath
python3 scripts/maynard_mk.py 105 11        # M_105 >= 4.0021 (about 4 s)
python3 scripts/mk_table.py 11 30,38,50     # several k at once
python3 scripts/admissible.py 36 40 20000   # narrow admissible tuples
```
