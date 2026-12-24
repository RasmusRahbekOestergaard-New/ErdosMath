# Min-plus products via sparse modular listing (Liu, 13 Dec 2026): Lean formalisation

Lean 4.33.1, Mathlib `0df444a` (the pins used elsewhere in this repository). Everything below
compiles with no `sorry` and depends only on `propext`, `Classical.choice`, `Quot.sound`
(`lake env lean Axioms.lean` prints the list).

```sh
cd MinPlusLiu
lake exe cache get
lake build
lake env lean Axioms.lean
```

## What is formalised

The paper's main result is a running time, O(n^2.8543) on a word RAM. That bound rests on
Theorem 3.1 (sparse modular listing), whose proof uses the rectangular matrix multiplication
bound of [6], the spectral price estimates of [7] and Appendix A's fifteen address constructions,
checked numerically by the paper's verifier. None of that is in Lean here. What is here:

1. **The statement** (`Statement.lean`): Theorem 1.1, integer row, and Corollary 10.1, integer row,
   on the same word RAM as `Submission/EndStatement.lean` (machine, `BigO` and `SolvedInTime`
   copied unchanged). The min-plus problem asks for a witness index at every entry, as Theorem 1.1
   does. The real-input rows need the real-register machine of Appendix G and are not stated.
2. **Every self-contained exact step** of the integer algorithm and of the recovery machinery,
   proved in full.

| Paper | Lean | File |
|---|---|---|
| §1 definitions | `minPlus`, `IsWitness`, `minPlus_eq_iff` | `Basic.lean` |
| Prop 4.2 / end of §4: `nA + k` and `nB`; Euclidean division returns the minimum and the least witness, also for negative minima | `minPlus_encode`, `minPlus_encode_ediv`, `minPlus_encode_emod` | `Basic.lean` |
| Prop 4.2, recurrence (3): `C' = 2C + min_{k : X+Y=C} (a + b)` | `minPlus_bit_step` | `Basic.lean` |
| Prop 4.2, carry witness (4): `x + y = z ⇔ c₀ = 0 ∧ xᵢ + yᵢ + cᵢ = zᵢ + 2cᵢ₊₁`, `cᵢ = xᵢ ⊕ yᵢ ⊕ zᵢ` | `add_eq_iff_carry` | `Carry.lean` |
| Prop 4.2: a false pass violates a pattern at one or two neighbouring positions | `false_pass_local` | `Carry.lean` |
| Lemma 4.1: `4^Q ≤ (2Q+1)(2Q)^{π(2Q)}` (Ω(Q/log Q) primes) | `four_pow_le_primes` | `Filter.lean` |
| Lemma 4.1: a nonzero residual below `3·2^H` has ≤ `H + 2` prime divisors | `card_primeFactors_le` | `Filter.lean` |
| Lemma 4.1: rounding hash `h(x) = ⌊g(bx mod r)/r⌋`, `h(X)+h(Y)−h(Z) ∈ {0,−1} (mod g)` | `roundHash_sum`, `roundHash_sum_mod` | `Filter.lean` |
| §4 «Packing the tests»: carry-free mixed radices turn t tests into one congruence | `packed_add_iff` | `Filter.lean` |
| Lemma 2.3: irreducible `E` of degree `d` over `F_q` | `exists_monic_irreducible` | `Buckets.lean` |
| Lemma 2.3: `M₀M₂ − M₁² = Σ_{k<ℓ} c_k c_ℓ (u_k − u_ℓ)²` | `moment_identity` | `Buckets.lean` |
| Lemma 2.3: singleton test, `c_k = M₀`, `u_k = M₁/M₀` | `singleton_of_moments` | `Buckets.lean` |
| Lemma 2.3: expansion above `qs/2` gives a singleton bucket | `exists_singleton_of_expansion`, `exists_singleton_bucket` | `Buckets.lean` |
| Lemma 2.3: the peeling queue recovers the whole support | `peel` | `Buckets.lean` |
| Lemma 2.3, expansion: `s ≤ h^m` names occupy ≥ `D·s` seed–bucket pairs when `D + m(h−1)(d−1) ≤ q` (polynomial method) | `pv_expansion` | `Expansion.lean` |
| Lemma 2.3: more than `qs/2` pairs occupied when `2m(h−1)(d−1) < q` | `pv_expansion_half` | `Expansion.lean` |
| Lemma 2.3: some name is alone in its bucket; peeling recovers every set of ≤ `h^m` names | `pv_exists_singleton`, `pv_peel` | `Expansion.lean` |
| Lemma 2.2: bounded digits are determined by `Σ tᵣ μᵣ` for separated forms | `digits_unique`, `digits_unique_of_separated` | `Decoding.lean` |
| §5.1, (6): `|2ᵗFₜ − F₀| ≤ Σ_ℓ 2^ℓ Σ_groups E_{ℓ,g}` | `halving_bound`, `halving_bound_groups` | `Decoding.lean` |
| Cor 10.1: `s` squarings give least weights of walks with ≤ `2^s` steps (zero loops) | `sqPow_spec` | `Squaring.lean` |
| Cor 10.1: without negative cycles, walks shorten to < `n` steps | `exists_short_walk` | `Squaring.lean` |
| Cor 10.1: replacement weight `8nW`; a value ≤ `nW` iff reachable, and then it is the distance | `apsp_by_squaring` | `Squaring.lean` |
| Lemma 4.1: nonnegative extras of mean ≤ `E` are ≤ `2E` for half the primes; a qualifying count is within `3E` | `markov_half`, `qualify_within` | `Covering.lean` |
| Lemma 4.1 / §5.1: averaging gives a candidate covering a `k/m` fraction; `j` greedy rounds leave ≤ `(1 − k/m)ʲ`; `⌊log₂ #O⌋ + 1` primes cover all outputs | `exists_good_candidate`, `greedy_cover_fraction`, `greedy_cover_log` | `Covering.lean` |
| §6: band starts are separated, form a longest separated sequence, and every value lies in a band `[g, Ng]` | `bandStarts_separated`, `bandStarts_longest`, `bandStarts_cover` | `Bands.lean` |
| Lemma 6.1: successive signs give `∑ ε_g ε_h K_{gh} ≤ ∑ K_{gg}`, also from an approximate matrix | `sign_choice`, `sign_choice_approx` | `Bands.lean` |
| Lemma 6.1: `E_λ = ∑ ε_g ε_h (1 − |S_g − S_h|/λ)₊ ≥ 0`, via `λE_λ = ∫ (∑ ε_g 1_{[S_g, S_g+λ]})²` | `energy_eq_integral`, `energy_nonneg` | `Energy.lean` |
| §7.2, (8): `S` increases, `c = S/d` does not increase, `c` changes only at cuts | `auxScale_mono`, `auxRatio_anti`, `auxRatio_succ_of_not_cut` | `Scales.lean` |
| Lemma 7.2, large residual: summation by parts over the cuts; some cut has a large partial sum | `sum_by_parts_levels`, `sum_by_parts_cuts`, `exists_large_cut` | `Scales.lean` |
| §8: `|V_{k,t} − V_k/t| < 2`; a hit `4 ≤ V_{k,t}` gives `V_k > 2t` | `scaledFloor_sub_lt`, `hit_implies_gt` | `Scales.lean` |
| §10: `2ᵗ C(a,t) ≤ C(a+b,t)` for `a ≤ b`; at most a `2⁻ᵗ` fraction of placements of the new names make `t` fixed positions all new | `two_pow_mul_choose_le`, `card_superset`, `two_pow_mul_card_superset_le` | `LasVegas.lean` |
| Lemma 2.1: values at `2b − 1` points determine the product of two polynomials of degree `< b` | `toom_unique` | `Appendix.lean` |
| Lemma 4.1, multiplier stage: a false congruence passes the rounding hash for at most `4r/g + 1` of the `r` multipliers | `pass_window`, `card_window_le`, `card_pass_le` | `HashCount.lean` |
| §6: a split at a largest gap `w` separates pairs at distance in `[w, Lw]`; dyadic scales `2ʲ b` cover `[b, 2ᴶ b]` | `gap_split`, `exists_dyadic_scale` | `Gaps.lean` |
| Lemma 7.1: disjoint sets of ≥ `L₀` vertices number at most `n / L₀` (roots) | `card_roots_le` | `Gaps.lean` |
| Lemma 8.1: a step `d' ≤ Kd` has `c(max(G,d'))d' ≤ K c(max(G,d))d` and `S(max(G,d')) ≤ K S(max(G,d))` | `other_step_bound` | `Gaps.lean` |
| App. E: block inverse `[[P + PEQCP, −PEQ], [−QCP, Q]]` with `Q = (F − CPE)⁻¹` (both sides); ball growing gives `2^⌊R/N⌋ ≤ V` | `mul_block_inverse`, `block_inverse_mul`, `ball_radius` | `Appendix.lean` |
| §10: a `2⁻ᵗ` tail gives `E[X] ≤ 1`; union bound `n² n³⁸ ≤ 2^{40⌈log₂ n⌉}` | `sum_le_card_of_tail`, `union_bound_clog` | `Tail.lean` |
| Lemma 7.2, large residual: least squares gives `Uᵀr = 0`, `hᵀJξ = 0`, `hᵀy = ‖r‖²` for `h = Vᵀr` | `lsq_orthogonal` | `Fitting.lean` |
| Lemma 7.2: rounded cut-row multipliers are within 2 of `Z_a h_f`; the cut form satisfies `n²⁰⁰a < |W_aξ| < a'/n²⁰⁰` | `floor_multiplier_close`, `cut_form_window` | `Fitting.lean` |
| Lemma 7.2: inserting the form at a cut lengthens the longest separated sequence | `insert_at_cut` | `Fitting.lean` |
| Lemma 7.2, small residual: nearest rounding moves a row by ≤ half its coefficient mass; `k` lower approximations give relative error ≤ `kδ`; `S(w_f)/2 ≤ D_f ≤ 4S(w_f)` | `round_row_error`, `prod_rel_error`, `denominator_bounds` | `Fitting.lean` |
| Prop 4.2 / end of §4: shifting both operands moves the minimum by `α + β` and keeps the witnesses | `minPlus_add_const` | `Iterate.lean` |
| Thm 1.1, integer part: `L` refinements by (3) from `C = 0` give `A ⋆ B` (the outer bit loop) | `minPlus_prefix_iterate` | `Iterate.lean` |
| Lemma 4.1: false sums of `H` bits are caught by at most `(H + 2) F` prime–index pairs | `sum_card_prime_dvd_le` | `Iterate.lean` |
| Lemma 4.1: `F_{j+1} ≤ c(1 + F_j/g_j)` gives `F_t ≤ c^t (t + F_0/∏ g_j)` over the filter stages | `stage_bound_iter` | `Iterate.lean` |
| Lemma 4.1: `π(2Q)(⌊log₂ 2Q⌋+1) + ⌊log₂(2Q+1)⌋ + 1 > 2Q` (Ω(Q/log Q) primes) | `primeCounting_lower` | `Iterate.lean` |
| Prop 4.2: the least bit sum with positive class count gives the increment in (3) | `least_positive_class` | `Iterate.lean` |
| Thm 1.1 / Prop 4.2 rate comparisons: `3 − p < σ < 2.8543`, `9/4 + 4p/3 < 3 − p`, filter rates `2p/3, p/3` | `rate_chain`, `filter_rates`, `filter_stage_rates` | `Rates.lean` |

## Not formalised

* **Theorem 3.1** (listing at rate σ = 2.85429, τ = 2.85485) and Appendix A, B, D, F: depends on
  the rectangular multiplication bound (1) from [6], the spectral duality of [7], and the numerical
  verifier. This is the core of the running time.
* **Lemma 2.1** (implementation of complete products): the cost model of bilinear algorithms.
* **Lemma 2.3, sizes and running time**: the expansion bound and full recovery are proved for the
  Parvaresh–Vardy buckets (`Expansion.lean`); the choice of `q, h, m` and the `Õ(n^ε K)` time bound
  are not.
* **Lemma 4.1**: the prime-stage count and the assembled `O(n^{1−p})` false-pass bound (averaging, greedy
  covering and the multiplier stage are proved in `Covering.lean` and `HashCount.lean`).
* **Sections 5–10** (real inputs): reference sets and Proposition 5.1, the prefix bound of Lemma 6.1 from the
  energy, activation (Lemma 7.1), the cycle basis and solve of Lemma 7.2 / Appendix E (its exact steps are in
  `Fitting.lean`), the scale argument of Lemma 8.1 and
  the Las Vegas expectation. Proved: the halving identity (6), the band, sign and energy steps of §6,
  the scale (8) and summation by parts of §7.2, the rounding bound of §8 and the `2⁻ᵗ` bound of §10.
* **The word-RAM program.** `Theorem_1_1_integer` and `Corollary_10_1_integer` are stated, not proved.

## Credit

Mathematics: Yilin Liu, *Min-plus products via sparse modular listing*, 13 December 2026.
The word-RAM definitions in `Statement.lean` are copied from `Submission/EndStatement.lean`
(Apache 2.0, see `LICENSE-3SUM` and `NOTICE` at the repository root). Lean formalisation directed by
Rasmus Østergaard and written with Claude.
