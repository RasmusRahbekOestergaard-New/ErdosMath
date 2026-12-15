# Removing rows S74–S81 from the 158 manuscript: what changes, line by line

All references are to labels in the 158 manuscript (Glazer / GPT-6.3 Astra, commit 83f91d4). The
manuscript is read as data; its analytic statements are not verified here. This note only establishes
what the manuscript's own comparison gives when the eight rows that need the hybrid large sieve are
not available.

## 1. Where the hybrid sieve enters

- Estimate T (Proposition `ternary:prop`) has two alternative hypotheses: the direct conditions
  `ternary:conditions` and the alternative `ternary:alternative`. Only the alternative uses
  Proposition `hybrid:fourth`, which consumes the hybrid sieve hypothesis `hybrid:young`.
- Section `ternary:rows` checks the direct conditions on "the 77 direct rows": P, S1–S73, C1–C3. It
  states that on S74 the direct margins are negative (b2 = −535/2, b3 = −541), and that S74–S81 use
  the alternative. "The last two C rows do not require T."
- Section `arithmetic:inputs` lists the same split: T by the direct test on P, S1–S73, C1–C3, by the
  alternative on S74–S81. Estimates B, L and O do not use the hybrid chapter.
- The manuscript's own scope note (YOUNG.md) says the trace in the hybrid chapter consumes the
  hypothesis, T uses the fourth moment for S74–S81, and no later step imports anything else from it.

So without the hypothesis the law of Proposition `arithmetic:law` is available on rows P, S1–S73 and
C1–C5 exactly as in the manuscript, and is not available on rows S74–S81. Nothing else is lost.

## 2. What a row is used for in the comparison

Section `comparison:rows`: for a prefix of exterior shells 3191..j, an inner shell r is assigned to
the first row, in the order P, S1..S81, C1..C5, end, whose level is at least (r+j)h. The group z_i of
inner shells assigned to row i gets a residual label u_i with
`comparison:mixed`: M_x(u_i; z_i, H) = M_x(P; z_i, H) + o(1). For an S row u = 24·1_{S_i}
(identity `signed:fiveform`, which needs B, L and T on that row); for a C row u is the residual of
`signed:laterform`; for the terminal row u = P.

The manuscript then states: "each S_i group can instead use u_{C1} in `comparison:mixed`, since its
upper label sum is at most .532481 < .532888." This is the identity of row C1 applied to a rectangle
whose label sum is below the level of C1. It uses B, L and the direct T on row C1 only.

Consequence. A group assigned to S74..S81 loses the identity u = 24·1_{S_i} and keeps the C1 identity.
Groups assigned to other rows are untouched. The assignment of shells to rows is unchanged (the levels
are unchanged); only the label used on eight of the groups changes.

## 3. The squares (`comparison:squares`)

The manuscript splits each S group as (a_i, b_i) = (α_i u_{S_i}, (1−α_i) u_{C1}) with 0 ≤ α_i ≤ 1 free,
and uses the nonnegative sum `comparison:pointwise` with the two denominators
K_S = Σ_j 24 w_j 1_{S_j} / J_j and w_* λ_m k_m.

Without rows S74..S81:

- take α_i = 0 for i ≥ 74 (allowed: 0 ≤ α_i ≤ 1), so a_i = 0 and b_i = u_{C1};
- take w_j = 0 for j ≥ 74 (shares are only required to be nonnegative; see section 4).

Then every step of the manuscript's argument goes through verbatim:

- "Every quotient is zero where its denominator vanishes. The corresponding numerator vanishes there,
  by the nesting of the S_l": the numerators a_i U_i with i ≤ 73 are supported on S_i ⊂ S_73, where
  K_S = 24 v_l > 0 on S_l \ S_{l−1} provided v_l = Σ_{l ≤ j ≤ 73} w_j / J_j > 0. This needs w_73 > 0
  (the manuscript's condition w_81 > 0 with 81 replaced by 73). If v_l = 0 for some l ≤ i one takes
  α_i = 0 for that group as well.
- Inner squares: the coefficient of ‖z_{S_i}‖² is α_i² c_i + (1−α_i)² d_1 / w_*, with
  c_i = Σ_{l ≤ i} A_l / v_l (`comparison:annuli`), now with v_l summed to 73. For i ≤ 73 the minimising
  α gives V = (1/c_i + w_*/d_1)^(−1); for i ≥ 74 (α = 0) it gives V = d_1 / w_*.
  The bounds A_l (`costs:M`) and J_l (`costs:J`) for l ≤ 73 are statements about the simplex of prime
  exponents of N and about Lemma `costs:ordinary` (estimate O); they do not involve rows 74–81.
- Exterior squares: K_S costs at most (Σ_{j ≤ 73} w_j) ‖H‖² ≤ (1−w_*) ‖H‖², by `costs:J` for each
  j ≤ 73 separately. The second family is unchanged, so `comparison:outer` holds.
- Mixed terms: `comparison:mixed` is used with u_{S_i} only for i ≤ 73 and with u_{C1} on every S group
  with weight (1−α_i); both are available.
- Rows C1..C5 and the terminal row: V = d_i / w_* and d_sep / w_*, unchanged.

So `comparison:prefix` holds with

    V_{S_i} = (1/c_i + w_*/d_1)^(−1)   (i ≤ 73, c_i with suffix sums cut at 73),
    V_{S_i} = d_1 / w_*                (74 ≤ i ≤ 81),
    V_{C_i} = d_i / w_*,   V_end = d_sep / w_*.

This is exactly the rule implemented in `scripts/glazer_prices.py` (`run(recs, drop_from=74, ...)`).
The earlier rule was right. One implementation detail was tightened: when a suffix sum L'_l rounds to
zero the script used to substitute 1 (an error of relative size 10^(−26), but not an upper bound); it
now sets α_i = 0 from that row on. This case does not occur with the printed or the re-allocated
shares (w_73 > 0 in all 282 records), and the prices are unchanged.

## 4. Constraints on the shares

The manuscript's constraints (`comparison:squares`, `prices:recurrence`):

1. w_1..w_81, w_* nonnegative, of sum one, "They may vary with the prefix".
2. w_81 w_* > 0. Its role is only positivity of the two denominators where the numerators live
   (section 3). Without rows 74–81 it becomes w_73 w_* > 0, or more precisely v_l > 0 wherever
   α_i > 0 is used.
3. Block ends strictly increasing from 3190 to 3477; Q_b positive and strictly increasing. These
   concern the exterior prices q and are not changed.

The re-allocated shares: for each record, λ ∈ {1/60, …, 59/60} is the new common share and the printed
shares of rows 1..73 are rescaled to total 1 − λ; rows 74..81 get zero. They are exact rationals,
nonnegative, of sum one, with w_* = λ > 0 and w_73 > 0. The script asserts nonnegativity, sum ≤ 1 and
w_* > 0 in every record. The choice of λ is made by a floating-point heuristic, which is harmless:
any admissible shares give a valid inequality. The integer recurrence keeps the manuscript's rounding
directions (floors in L' and R, ceilings in N, V' and the charges), so p_r ≤ (1 + D_r)^(−1) still holds.

A sum less than one would also be valid (the exterior cost only decreases), which is why the variant
"shares as printed with rows 74–81 zeroed" is admissible too; it is not used because it leaves infinite
prices on shells 3182–3186.

## 5. Does anything else depend on rows S74–S81?

- The mask of `intro:mask`, the exterior domain `costs:domain` and the free prime law
  `comparison:inner` do not mention the rows.
- The telescoping of `comparison:prefixes` uses only `comparison:prefix` for each prefix.
- The prices d_1..d_5 (`costs:full`), d_sep (`comparison:terminal`) and the weight K_0 (`costs:Kzero`)
  are defined on the C rows and the prime; they do not involve S rows.
- The polygon bound in `costs:pairs` assumes δ ≤ .0141155, i.e. a ≤ a_81; fewer rows only shrink the
  range.

## 6. Is there a hidden dependence on the number of sites in A_l, J_l, d_i?

No. Reading `costs:five`, `costs:pairs`, `costs:mixture`, `costs:bins`, `costs:price`:

- A_l bounds 24·Λ(S_l \ S_{l−1}), where Λ is the unordered mass on the simplex of prime exponents of
  N = n + h_i, the detected integer. The constants 3300, 5⁴/720 come from five-prime products of N.
- J_l bounds M_x(24·1_{S_l}; g, g) / ‖g‖² through Lemma `costs:ordinary`, whose right side is
  (Σ c(M_0)/M_0) ‖g‖² / s. The number of retained sites enters only through the array g and its norm
  (the lemma's proof uses the owner factor (k−1)^ω and B_0^k, which are absorbed in the normalisation).
- d_i = Λ(u² / K_0) on bin lists of the exponents of N; again a statement about N alone.

So the price recurrence is the same for 36 positions. What we have NOT done is recompute the numbers
d_1..d_5 and d_sep themselves (the manuscript obtains them from its signed coefficient tables and
mixture shares over 2990 to 168233 bin lists). They are taken from the manuscript.

## 7. What remains assumed here

- All analytic statements cited above (in particular `comparison:mixed` with u_{C1} on S groups, and
  the direct case of Estimate T on the 77 rows).
- The numerical values of d_1..d_6, of the level cuts and of the a-thresholds, as printed.

## Addendum: the second open item (error allowances at 36 sites)

Recomputed in `scripts/cert_pfu.py`, `scripts/cert_mask.py` and `scripts/cert_marked_allow.py`; see README 8h.
One k-dependence that the earlier checklist missed: in `kernel` the linear insertion is rewritten with the
coefficient (k−1)h₀ of H, so the per-site coefficients f_j depend on k. At 36 sites Σ|f_j| = 3.2471 (printed
bound 3.23), Σ a_j|f_j| = .13905 (printed .136), and the rule of `kernel:mass` gives (.2955, .2441, .1226, .1798,
.1485) in place of (.30, .25, .125, .175, .15). The printed .175 for E is too small at 36 sites; nothing else
breaks. The constant 10.44 in `marked:ellipse` becomes 3.2471² < 10.55, which enlarges the 2·10⁻¹³ local rule
error by about one percent.
