# Analytic audit of the 158 manuscript for 36 positions without rows S74–S81

One-session audit (15 December 2026) of the TeX sources of the Glazer / GPT-6.3 Astra manuscript
(chapters arithmetic, local, bilinear, smooth, hybrid, ternary, signed, costs, comparison, prices,
probes, plus CLAIMS/FINDINGS/YOUNG/SOURCES) and of Liu's v6 text. The manuscript is read as data.
Nothing here is a proof of H_1 <= 162.

Status labels: **[R]** verified by re-derivation here; **[N]** checked numerically here (small cases);
**[C]** read and checked for internal consistency only; **[M]** relies on my memory of the literature;
**[X]** not checked.

Scratch scripts (not in the repo): `rows.py` (all row tables), `local.py`, `curve.py` (finite-field
checks). Their results are quoted below.

## 1. Dependence on the number of positions k

Summary: in the chapters arithmetic, local, bilinear, smooth, ternary, signed, costs, comparison and
probes, k never enters an inequality with a threshold. Y, the cap .14825, A, O, X, X', X_0, P_0, the
shells, the mask, the row table, the terminal bands, K = 400000, and every exponent budget are
independent of k. k enters only through (a) the number of coordinates in A_k, A_{k-1}, B_0^k, C_0,
(b) implied constants O_k(.), (c) the owner factor (k-1)^omega(q/W), (d) explicit combinatorial
coefficients in the multiplier, (e) operator constants in prices/conclusion (numerical side).
The distribution estimates B, L, O, T are stated with no reference to k at all.

| # | Place (label) | How k enters | Verdict at k = 36 | Status |
|---|---|---|---|---|
| 1 | opening: admissibility | residues mod p <= 31; "larger primes have more classes than positions" | 36-tuple {158-tuple, 162} admissible; 37 > 36 | [R] recomputed |
| 2 | intro:criterion, (intro:square) | none (pointwise algebra); "158" becomes diameter 162 | verbatim | [R] |
| 3 | arithmetic:weight: B_0, C_0 = x/(W B_0^k), A_k, A_{k-1}, erasure identity (arithmetic:hit) | exponent of B_0, number of coordinates | verbatim with 35->36, 34->35; identity x/(phi(W) log x) B_0^{-(k-1)} = C_0 is algebraic | [R] |
| 4 | Lemma arithmetic:ordinary | stated for d coordinates; supports <= .4999 each; local sum 1 + d/(p-1) + O_d(p^-2), product O_d(B_0^d) | verbatim (already uniform in d) | [R] |
| 5 | harmonic law, (arithmetic:marks), sampling | one-site statements | no k | [C] |
| 6 | arithmetic:masks (I_0, O_0, (arithmetic:joint), (arithmetic:ordinarytail)) | conditions on retained totals and tails only. M_j is a sum over all k sites of tails rounded up per site: rounding only makes the test stricter, so the support claim holds for any k (the mask *loss* changes: numerical side) | verbatim | [R] for (arithmetic:joint) and the automatic bound .4999 |
| 7 | arithmetic:progressions: coefficient bound B_0^{-(k-1)} prod(1+1/(p-1))^{k-1} << tau(D); owner factor (k-1)^omega(q/W) | constants; the distribution estimates must tolerate tau(q)^{log_2(k-1)}: 5.09 -> 5.13 | holds: B has "fixed K >= 0", T "fixed C >= 0", L and O allow lambda_q of size x^{o(1)} with power saving | [R] |
| 8 | Lemma arithmetic:padding, packing, Lemma arithmetic:split, Lemma arithmetic:allocation | none | verbatim. Checks D >= .296501 (min on S1, equality) and E_r >= .103431, >= .131551 on C rows reproduced | [R] numbers, [C] allocation case analysis |
| 9 | Prop. arithmetic:law | A_{k-1}, fourth-moment bound via divisor function of prod_{j != i}(n+h_j), local means with k-1 retained sites; "15(.0699) > 1" slot bound is about N, not k | verbatim; O_k constants only | [C]; the P-row case split (three atoms > 1-2a, remainder <= (3a-1)/2) [R] |
| 10 | local (all of it) | none | verbatim | see section 2 |
| 11 | bilinear (all of it) | none; tau(q)^K with K fixed | verbatim | see section 2 |
| 12 | smooth (L and O) | none; O lives at level 2Y = .5732 with cap .149 and tail bound max(.2, Y - 1.5v): depends on Y only | verbatim | see section 2 |
| 13 | ternary (T) | none | verbatim | see section 2 |
| 14 | signed:null, (signed:fiveidentity), (signed:laterform) | none: statements about the prime factorisation of N = n + h_i | verbatim | [R] the table D, T_3, E and D + 2T_3 - 6E = P - 24*1_{S_a}; reductions to B/L/T [R] |
| 15 | Lemma costs:ordinary | (k-1)^omega owner factor; "auxiliary zero class and the k-1 retained classes are distinct"; prod(1 + k/(p-1)) << B_0^k | verbatim with 34->35, 35->36; V + 2s <= .552 and the O range do not involve k | [C] |
| 16 | costs:M, costs:J, costs:mixture, costs:bins, costs:price (A_l, J_l, K_0, d_1..d_6) | none | verbatim; A_l formula [R]; J_l grid sums, d_i [X] (taken from the manuscript) |
| 17 | comparison (rows, squares, prefixes) | "direct sum over the k sites" only | verbatim | [C]; see section 3 |
| 18 | prices:recurrence | none | verbatim | repo scripts |
| 19 | prices:erasure: D_1 = kY c/(k-1) with e^c >= k, D_q, D_p with k and k-2 | explicit | recomputed in the repo (8e) | not re-audited |
| 20 | probes: "Put k = 35"; c_*, b_L = sum (l_j + (k-1) h_0^* h_j^*) b_j, orbit counts k_j in (probes:orbits) | explicit algebra | use k = 36 (repo: c_* = .282921404230) | [R] the formulas for c_*, b_L |
| 21 | Prop. probes:law: budgets .148 + .0001 < rho, Y + .186 = .4726 <= .4728, 2(.4728) < 1; O_k(p^-2) errors | budgets do not involve k | verbatim | [C]; local mean (probes:local) [R] |
| 22 | conclusion: 2 sqrt(kY m S_F) + 2 sqrt(kX' n S_U), coefficients 14/13, 26/25 | k in the Cauchy constants | recomputed in the repo | not re-audited |
| 23 | kernel/unmarked/slabs/virtual/marked | many (e^{(k-1)s}, 1/k averages, Y/delta + k < 1024, sum |f_j| ...) | numerical side, repo 8e/8h/8i | not re-audited |

No statement in the nine chapters fails or is unclear at k = 36 for a reason specific to k. Liu's
paper runs the same reduction (same rows, mask, levels) with 34 positions, which is independent
evidence that the reduction is uniform in k [C].

## 2. The four distribution estimates in the Young-free configuration

Common facts.
- The manuscript's only external analytic inputs are: Deligne (Weil II 3.3.1, 3.4.1), Katz GKM (4.1.1,
  4.1.2, 7.4.3, 1.13.1, 2.0.5-6, 2.3.1-3), Lu-Zheng (Forum Math. Sigma 2022) and two Stacks tags for
  local acyclicity, Green-Tao (1.1)/Prop. A.1 (i.e. Davenport's bound for sum mu(n) e(n alpha)),
  Montgomery-Vaughan Ch. 9, PNT/Mertens. All refereed. It does **not** use Polymath8a, BFI, FKM,
  Song-Yue or Stadlmann as inputs (history only). The three AI manuscripts [Incidence], [Sharp],
  [Short] are cited for method; the proofs are in the text. So every distribution estimate rests on
  the manuscript's own unrefereed proofs on top of Deligne/Katz.
- Liu v6 does **not** re-derive them. His Theorems 2.9, 5.16, 5.17, 2.10 are quoted as
  "[Gla26, Propositions 5.2, 5.3, 6.1, 8.1]", with an added uniformity convention (Set-up 2.7:
  constants depend only on fixed data, not on scales). What Liu re-derives is the reduction
  (his sections 5-11). Liu is therefore not an independent check of B, L, O, T.

### B below 1/2 (Prop. bilinear:below)
Statement: alpha*beta, MN ~ x, both lengths >= x^{b_*}, divisor-bounded, beta with the
small-character property (bilinear:sw); then sum_{q <= x^{1/2-c}, squarefree} tau(q)^K |Delta_q| <<_A x L^{-A},
any unit classes, also with coprimality to a fixed j whose primes exceed exp(L^{1/3}).
Assessment: the classical Bombieri-Vinogradov theorem for bilinear forms (large sieve + Siegel-Walfisz
type hypothesis). Proof read; the bound (H^2+M)(H^2+N) step and the j-restriction [R]. The
(bilinear:sw) verification for a mu-factor uses Davenport's estimate (ineffective). Sound. No new input.

### B on terminal moduli (Prop. bilinear:terminal)
Statement: for each row (level T, threshold a) and its terminal moduli (band [T, T+2e-6], reserve/core
structure), coherent classes, N = x^gamma with a <= gamma <= 1/2 and (bilinear:sw): same conclusion.
Structure: dispersion with q = rj (r ~ x^{gamma-sigma}), completion (frequencies H = x^eps RJ^2/M),
second Cauchy keeping a divisor v of j_1 j_2, then Corollary local:refined on the sum over d | r.
- Exponent bookkeeping (bilinear:scales), (bilinear:cost), (bilinear:last) **[R]**: without the
  two-period factor the condition is 4t - 1.7 < gamma.
- The whole table of margins **[R]** by integer arithmetic over the 85 rows: 93024, 114227, 59, 29083,
  73280, 1 (attained on S18 and S79), 5966, 17185; C4, C5: d_0 <= -112, E <= -532. All as printed.
- Lemma local:box and Lemma local:incidence follow from the two matrix bounds (local:matrix) by
  completion and the collision count; I re-derived the row count, the identification with R_{E,j}(b),
  the collision bound and the final normalisation **[R]**. (local:exact), the norm bound <= c p^{3/2} and
  the entry bound **[N]** for p <= 43 (formula exact to 1e-14, including the sign questioned in G40;
  norm/p^{3/2} <= 2.7).
- Lemma local:four (entries of a product of four normalised factors with distinct centres are
  O(p^{-1/2}) off the centres) **[N]** for p <= 43 (max |W| sqrt p <= 2.8, while centre-centre entries
  stay of size .2, as the lemma's exception predicts); proof **[C]** only. It is a new l-adic argument
  (iterated convolution with a pulled-back Kl_3, H^2_c = 0 by inertia at the new centre, lissity of
  R^1 pi_! through Lu-Zheng universal local acyclicity, Swan bound through traces over all extensions).
  The strategy is standard in spirit (Katz/FKM style); the lissity argument is unusual and I did not
  verify it.
- Lemma local:periods (two differencing steps in the dual plane) **[C]** only.
- Comparison with the refereed literature **[M]**: Polymath8a Type I at gamma = .4 gives level
  .5233 (and .525 from its condition 64 varpi + 2 sigma < 1 alone). The manuscript's norm-only
  condition gives exactly .525 at gamma = .4 and needs the two-period saving (Lemma local:four) for
  the .000858 above it on row P, and for all S rows and C1-C3. For larger gamma it is far beyond
  Polymath8a (at gamma = .465: .5412 against about .529). By my count a Weil-only treatment of the
  same dispersion gives t < (5 + 3 gamma)/12, the manuscript's t < (5.1 + 3 gamma)/12: the gain from
  averaging over d is modest and not implausible.
Needed in the Young-free configuration on P, S1-S73, C1-C5 (C4, C5 without local:four).
Status of inputs: Deligne/Katz refereed; Lemma local:incidence essentially re-derived given
(local:matrix); Lemma local:four, Lemma local:periods unrefereed.

### L and O (Prop. smooth:terminal)
Statement: sum over m ~ M, q, v of alpha_m lambda_q W(v/N) (1_{mv = A (q)} - 1_{(mv,q)=1}/phi(q)) << x^{1-kappa},
arbitrary |alpha|, |lambda| <= x^{o(1)}, coherent classes; L: any S or C row, t in its band,
n = log_x N >= I = 1 - a - zeta; O: .573204 <= t <= .573210, n >= .448, primes of q split into two
lists with cap .149 and tails <= max(.2, .2866 - 1.5v).
- Long range n >= 2t - .659: Cauchy over (r, m), Poisson twice, Weil's bound for Kloosterman sums;
  cost L^{3/2}/x with L = Q^2/R <= x^{.66}. **[R]** including the normalisation. Classical.
- Short range: Lemma local:incidence; L uses the entry bound, O the norm bound.
  L exponents 1 + 6h + 9 delta - 4n <= -.005248 (worst row **C1**) and 3h + 4 delta - n <= -.1026 **[R]**;
  i.e. L holds for n > 3t - 5/4. O margins .101458 and **.000360** **[R]**; O packing (F = .14905,
  J_0 = .1254, D >= .298754, greedy insertion) **[R]**. L packing case analysis **[C]**.
External inputs: Weil (rank 2), Deligne for K_3, K_4 via Katz 4.1.1. No preprint. This is the
best-supported of the new estimates: given (local:matrix) I could follow every step I tried.

### T, direct case (Prop. ternary:prop under (ternary:conditions))
Statement: a(n) = sum alpha(m) W_1 W_2 W_3 over m n_1 n_2 n_3 = n, M = x^mu, squarefree q ~ x^t with
coherent classes and a selected divisor d_* ~ x^delta; if 2t - 1 < delta, delta + 3t/2 + mu < 1,
3 delta + t + 2 mu < 1 (fixed margins) then sum tau(q)^C |Delta_q(a)| << x^{1-eta}.
- Deduction of the three conditions from (ternary:bound) via (ternary:three) **[R]**.
- Row table **[R]** for all 77 direct rows: P (59485.5, 118965), S73 (553.5, 1101), C1 (4879, 9752),
  C2 (847, 1688), C3 (6815, 13624); first margin 2 millionths by construction. S74: -267.5, -541.
  Even optimising delta, the direct window is empty from S74 on (width -261.5) and has width 373 on
  S73, 569 on C2. So "direct fails exactly on S74-S81" is correct.
- Lemma ternary:sieve, bound (ternary:bound): N(U^2 + dN + d^4 M^2 N/U). **[C]** only. Its proof
  (positive enlargement, switch to the complementary divisor of the determinant, character expansion
  of the Kloosterman kernel, three Poisson summations with a common time, cancellation of the
  constant mode after summing valuations) is about 900 lines and new. Inputs: |K_3| <= 3 (Deligne),
  Gauss sums, the classical large sieve with a t-integral (proved inline as (ternary:ls)). It does not
  use (ternary:curve)/(ternary:both) (those feed only the averaged estimate) and does not use the
  hybrid chapter.
- Sanity checks **[M]/[R]**: the trivial large sieve gives N(dU^2 + N); the lemma trades this for
  N(U^2 + dN + ...), which is consistent with every necessary lower bound I tried. At mu = 0 the
  conditions give level 4/7 for d_3 on factorable moduli, the same as Polymath8a Type III (from
  memory). For mu > 0 the manuscript claims t < 4/7 - 2 mu/7, Polymath8a (balanced N_i) 4/7 - 3 mu/7.
  On row P (pairs > x^{.6}, atoms < x^{.4}) Polymath8a's Type III condition sigma > 1/18 + 28 varpi/9
  holds (.0958 < .1), so row P is within the refereed range up to the shape of the moduli; S1-S73 and
  C1-C3 are not.
Status: unrefereed, not verified. This is the least-checked of the four.

### Differences between Liu v6 and the manuscript
1. Liu quotes the four estimates; he does not prove them. Statements agree (his (T1), (T2) are (8.1),
   (8.2); P-row numbers t_D in [.051724, .051726], margins .0594855, .118965 agree with ours).
2. Liu's C rows use short-block cutoffs r_0 = (.28, .265, .255, .20, .14), i.e. residual caps
   (.14, .135, .135, .10, .07), against the manuscript's r = (.27, .26, .24, 0, 0), caps (.13, .13, .12).
   Consequently Liu needs the alternative (T2) (Young) on C1-C3 and uses (T1) on C4, C5; the
   manuscript uses (T1) on C1-C3 and no T on C4, C5. The Young-free fallback of this repo must
   therefore use the manuscript's C1 data, not Liu's.
3. Liu states Theorem 1.1 without a hypothesis (Young's theorem is used as published); the manuscript
   states its theorem conditionally on (7.5).

## 3. Removal of rows S74-S81

Confirmed **[R]** by reading and by a search of all labels:
- `hybrid:` labels are referenced only in ternary.tex (lines 13, 407, 926, 1032-1033) and in
  opening/main/conclusion/specification/arithmetic as statements of scope. In ternary.tex they feed
  only (ternary:opbound) -> (ternary:combined) -> (ternary:averaged) -> (ternary:returnavg) ->
  (ternary:alternative). The direct chain (ternary:bound) -> (ternary:three) -> (ternary:conditions)
  uses (ternary:mass), (ternary:dualbound), (ternary:fixed), (ternary:quadratic), (ternary:density) and the
  inline large sieve (ternary:ls). The subsection called "Separation and the hybrid large sieve"
  contains only the classical character-and-time large sieve.
- local, bilinear, smooth, signed, costs, comparison, prices, probes contain no reference to the
  hybrid chapter. B, L, O are independent of it.
- T is consumed only through Prop. signed:null(iii) (three blocks) and the P row. On S_i, i <= 73,
  it is the direct test with mu = (3a_i - 1)/2.
- Fallback: comparison.tex states that each S_i group can use u_{C1}, "since its upper label sum is at
  most .532481 < .532888". This is justified by the manuscript's own lemmas: signed:section fixes a
  rectangle "with sum of upper labels at most the level of the row"; Lemma arithmetic:padding pads
  any modulus of exponent <= T + o(1) into the band of row C1; (arithmetic:joint) needs only
  T >= max(P_0, label sum). The C1 identity needs B (margin 30), L (margin .005248, the worst L
  row) and the direct T (margins 4879, 9752) on C1 only.
- With w_j = 0 and alpha_i = 0 for j, i >= 74, K_S uses J_j (estimate O) for j <= 73 only and
  the numerators live on S_i within S_73 where K_S > 0 if w_73 > 0. Agrees with notes/young_free_rows.md.
Not covered here: the price d_1 and the C1 coefficient table are taken from the manuscript [X].

## 4. The authors' own caveats and which still apply

No longer applicable (hybrid chapter unused): S01, Y1-Y7, G13, G41, F02, F08, G08, the H part of G19,
the S79 half of G35, and G02/G16's remark on (ternary:curve) (it feeds only the averaged estimate).

Still applicable:
- G04, G33, G34, G37, G12: no independent line-by-line review of R, L, B, O, T, V; earlier
  automated reviews were incomplete or interrupted; all dispositions are the author's.
- G02, G11, G16, G26, G14, G15 (S02-S04): coefficients/lissity/specialisation in Lemma local:four,
  Kloosterman normalisation. Needed for B on P, S1-S73, C1-C3.
- G35: the sixth bilinear margin is one millionth (now only S18 matters), fixed before the epsilons.
- G03, G17 (S05): Moebius twist in (bilinear:sw); ineffective constants.
- G18-G20, G36 (S06-S08): limits, continuity sets, the order "exhaust then cap".
- G09: probes (order of inversion and projection), at k = 36.
- G05-G07, G38, G39, G44: price data and C-row tables are trusted as printed; without S74-S81 the
  C1 price carries more weight.
- G10, G21, G29, G30, G42, G43, G46, G47: numerical enclosures; replaced by the repo's own k = 36
  certificates, which still assume the manuscript's formulas.
- G40 (sign in (local:exact)): confirmed numerically here for p <= 13.

## 5. Judgement

- Carry-over to 36 positions: high confidence. The analytic chapters are uniform in k.
- Young is avoided: high confidence (structural, checked by search and by reading both proofs of T).
- Truth of the conditional's hypotheses (the manuscript's estimates): not established. L, O and the
  norm-only part of B: plausible, I could re-derive most of the chain down to Deligne's bounds.
  B with two periods: depends on Lemma local:four (numerically consistent, proof unverified).
  T direct: depends on Lemma ternary:sieve (unverified, new, stronger than Polymath8a Type III in
  the mu-aspect on S1-S73 and C1-C3).
- Single weakest link: Lemma ternary:sieve, bound (ternary:bound), i.e. the direct ternary estimate,
  used with margins of 553 millionths (S73) and 847 (C2). Second: Lemma local:four behind Estimate B.
