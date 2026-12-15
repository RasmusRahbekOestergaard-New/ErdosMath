# Erdős Problem 307: notes

> **Prior work.** Much of what is below was found independently here, but is **not new**.
> V. Bonfioli, *On the equation n″ = n and a problem of Erdős and Barbeau on products of prime-reciprocal
> sums* ([github.com/ElVec1o/erdos307](https://github.com/ElVec1o/erdos307), Zenodo DOI 10.5281/zenodo.20684626,
> v1.78.2, 12 Dec 2026) already has: the structure theorem; the remark that "Σ ≥ 2" gives only ≥ 59; a Lean
> proof of |P ∪ Q| ≥ 60 (kernel `decide`, no `native_decide`); the coprime version ≥ 60; the bound r ≤ Σ'M' and
> the square-root search of §7; the Jacobi kill of §7; and a computer-assisted proof that **level 60 is empty**
> (|P ∪ Q| ≥ 61), formalised in Lean modulo one named statement (`StageAList`). It also identifies #307 with
> Conjecture 4 of Ufnarovski–Åhlander (2003) on 2-cycles of the arithmetic derivative, and has partial
> results at level 61. What this folder adds is an independent re-derivation, an independent Lean proof
> of ≥ 60, and an independent partial replication of the level-60 computation (§7).

Problem: are there finite sets of primes P, Q with (Σ_P 1/p)(Σ_Q 1/q) = 1?
Weakened version (erdosproblems.com): the elements of P are pairwise coprime integers, likewise for Q.
Examples are known only when 1 ∈ P ∪ Q, e.g. (1 + 1/5)(1/2 + 1/3) = 1, and every primary pseudoperfect
number gives one.

Notation: X = ∏P, Y = ∏Q, A = Σ_P 1/p, B = Σ_Q 1/q, and num S = Σ_{s∈S} ∏_{t∈S, t≠s} t, so that
Σ_S 1/s = num S / ∏S.

## 1. Structure theorem (Lean: `structure_thm`)

Assume P and Q are each pairwise coprime sets of positive integers, and AB = 1. Then

    num P = Y,   num Q = X,   gcd(X, Y) = 1.

Proof. Fix p ∈ P. Every term of num P except ∏_{t≠p} t is divisible by p, and ∏_{t≠p} t is coprime
to p, so gcd(num P, p) = 1. Hence gcd(num P, X) = 1, and likewise gcd(num Q, Y) = 1. From AB = 1 we get
num P · num Q = XY, so num P | Y and num Q | X. Then num P ≤ Y and num Q ≤ X, and the product
equation forces equality. Finally gcd(X, Y) = gcd(X, num P) = 1. ∎

Consequences:

* **P ∪ Q is pairwise coprime**, even in the weakened version. For primes: P ∩ Q = ∅.
* A = Y/X and B = X/Y. So A ≠ 1 (otherwise X = Y = 1, i.e. P = Q = ∅), and A + B = A + 1/A > 2.
* **Square test** (Lean: `square_test`). With S = P ∪ Q, M = ∏S = XY and N = num S:
  N = M(A + B) = X² + Y², so N + 2M = (X + Y)² and N − 2M = (X − Y)². Both are squares, and this
  depends only on the set S, not on how it is split into P and Q.

## 2. |P ∪ Q| ≥ 60 for primes (Lean: `card_ge_60`)

Σ_S 1/s > 2 gives only |S| ≥ 59: the first 58 primes sum to 1.99874…, and the first 59 to 2.00235…
For |S| = 59:

* No prime ≥ 797 can occur, since 1.99874… + 1/797 < 2.
* Exactly 49,961 sets of 59 primes below 797 have Σ 1/p > 2, and none passes the square test.
  `modkill.py` rules each one out by a quadratic non-residue modulo a small m.

The Lean proof runs a depth-first search `check` over the primes below 797, with the prune
"N/M + k/p ≤ 2 ⇒ stop", and proves it sound (`check_sound`). The search itself is evaluated by
`native_decide`. Lean's search covers every set of at most 59 primes in one pass, including elements ≥ 797.

## 3. The weakened version also needs ≥ 60 elements (when 1 ∉ P ∪ Q)

By §1, P ∪ Q is pairwise coprime, so its elements have distinct least prime factors. If s has least
prime p, then 1/s ≤ 1/p. So Σ 1/s > 2 again needs at least 59 elements, and the square test still
applies (§1 only used coprimality).

For 59 elements, the least primes form one of the 49,961 sets R. A composite element with least prime p
is at least p², so it costs at least 1/p − 1/p² in reciprocal sum, and this must be below the slack
Σ_R 1/p − 2 ≤ 0.00235. `weak59.py` enumerates every R and every admissible replacement: **there are
none.** So the weakened 59-element case is exactly the prime case, which fails the square test.
Hence every weakened example without 1 has |P ∪ Q| ≥ 60, and P ∪ Q pairwise coprime.

## 4. Reformulations

**Removing one element** (checked in `reformulations.py`). Let r ∈ Q, Q' = Q \ {r}, Y' = ∏Q',
B' = Σ_{Q'} 1/q. Then (P, Q) is a solution if and only if

    A · B' + Y'/X = 1,   and then   r = num P / Y'.

In the converse direction, integrality and coprimality of r are automatic. A·B' = (X − Y')/X gives
num P · num Q' = Y'(X − Y'). Since gcd(num Q', Y') = 1, Y' divides num P. Moreover r | num P is coprime to X,
and r·num Q' = X − Y' makes r coprime to Y'. So in the weakened version any coprime P, Q' satisfying
A·B' + Y'/X = 1 with num P > Y' gives a solution. For primes, r must also be prime. With r the largest
of 60 primes, this is the "Case 2" equation num P · num Q' = ∏Q'(∏P − ∏Q') from the earlier session:
r is determined by the split of the 59 smaller primes, but there are about 3·10²² splits.

**Two-element completion.** Let P₀, Q₀ be partial sets with X₀ = ∏P₀, Y₀ = ∏Q₀, a = num P₀,
b = num Q₀ and D = X₀Y₀ − ab > 0 (i.e. A₀B₀ < 1). Then adding p to P₀ and q to Q₀ gives a solution
if and only if

    (Dp − bX₀)(Dq − aY₀) = (X₀Y₀)².

This uses only A·B = 1. The structure theorem forces more (`earlier_runs/Erdos307_Tail_Completion`):
num P = ∏Q and num Q = ∏P read ap + X₀ = Y₀q and bq + Y₀ = X₀p, so

    Dp = bX₀ + Y₀²,   Dq = aY₀ + X₀².

So the two factors above are exactly Y₀² and X₀². **Each core pair (P₀, Q₀) has at most one completion**,
and one divisibility test decides it, however large p and q are. (Check: P₀ = {1}, Q₀ = {2} gives
D = 1, p = 5, q = 3.) A solution needs D | bX₀ + Y₀², where D = X₀Y₀(1 − A₀B₀) is huge unless A₀B₀ is
already extremely close to 1. Adding one element p to P changes D to pD − bX₀, and adding q to Q
changes D to qD − aY₀. Keeping D small means choosing elements greedily, as in Sylvester's sequence.
The examples with 1 work this way: P₀ = Q₀ = ∅ has D = 1. Without 1, the first 59+ elements push D
up to about X₀Y₀ ≥ 10¹¹⁰.

**Parity.** If 2 ∉ P ∪ Q, every term of num P is odd, so num P ≡ |P| (mod 2). Since num P = Y is
odd, |P| is odd, and likewise |Q|. If 2 ∈ P, then num Q = X is even, so |Q| is even. Hence either
(i) |P| and |Q| are both odd and 2 ∉ P ∪ Q, or (ii) 2 lies in one set and the other set has even size.
In case (i), P ∪ Q consists of odd primes with Σ 1/p > 2, and that needs **at least 1412 primes**:
the first 1,411 odd primes sum to less than 2; the first 1,412, up to 11789, sum to more. For
example, |P| = |Q| = 125 is impossible (`earlier_runs/Erdos307_125_Per_Side`, the same argument with
250 odd primes summing to 1.763). These are easy consequences of standard facts, not new results.

**|Q| = 2.** Q = {q, X − q} with A = q − q²/X, where gcd(q, X) = 1 and q ≥ 2. For q = 2 this means:
P is a set of odd pairwise coprime integers with Σ_P 1/p + 4/∏P = 2. That needs ≥ 1412 elements (odd
primes up to 11789 are needed to reach a reciprocal sum of 2). A sufficient construction: if S is odd
and pairwise coprime with Σ_S 1/s + 1/∏S = 2, take P = S ∪ {∏S + 4} and Q = {2, ∏P − 2}.

## 5. Why search does not work

The congruence conditions X | num Q and Y | num P each hold "by chance" with probability about 1/X and 1/Y.
Given them, the remaining size condition (A = Y/X exactly) costs only a polynomial factor. So the
expected number of solutions on a set S is about 1/∏S times a slowly growing factor. Sets with
Σ 1/s > 2 have ∏S ≥ 10¹¹⁰, while there are only about 10⁴⁷ subsets of the primes below 1000 of the
right size. Summed over all S, the heuristic count diverges very slowly (like (log N)²), so solutions with
astronomically large primes are not ruled out heuristically, but nothing is within computational reach.
For the same reason, local (mod m) obstructions are not expected: the congruences mod 2, 3, … give
parity-type constraints (e.g. if 2 ∉ P ∪ Q then |P| and |Q| are odd) but no contradiction.

Routes tried without success (earlier session): small moduli; the 60-prime case by splitting the
59 smaller primes (3·10²² cases, no effective pruning, because the condition is all-or-nothing modulo
every q ∈ Q'); and Pell-type equations b·u² − a·v² = −4M² (240-digit coefficients, class-group
computations far out of reach).

## 6. Possible next steps

* Level 61 (|P ∪ Q| = 61). Bonfioli has partial results; the methods of §7 extend, but the number of
  bases grows sharply.
* `card_ge_60` could go to google-deepmind/formal-conjectures (Erdős 307), but Bonfioli's Lean proof
  of ≥ 60 (and of ≥ 61 modulo `StageAList`) comes first.

## 7. Level 60: independent replication

Bonfioli proves level 60 empty: no solution has exactly 60 primes. This section re-does that computation
independently, with our own code and some different methods. Let S = R' ∪ {r} with r = max S,
M' = ∏R', N' = num R', and Σ' = N'/M'.

**Case 1: Σ' ≤ 2.** Then 1/r > 2 − Σ' bounds r, so this case is a finite list. `search/sixty.c` (mode 1)
enumerates 17,008,260 bases R' (17,008,215 without a safety margin; `scripts/count.py`), giving
535,697,739 pairs (R', r). Filters:

* Stage 1: squares modulo 18 small moduli. 1,062 pairs survive.
* Stage 2: Legendre symbols for primes 67–997. 0 pairs survive.

`search/test_filter.py` checks the C filters against Python.

**Case 2: R' is one of the 49,961 sets of 59 primes with Σ' > 2.** Write α = N' + 2M' and β = N' − 2M'.
Then the square test reads

    r·α + M' = □   and   r·β + M' = □.

Three facts are used (Lean: `Erdos307/Sixty.lean`):

* **Kill.** If a prime ℓ | α (or β) has (M' | ℓ) = −1, or more generally the Jacobi symbol (M' | d) = −1
  for some divisor d, then no r works (`kill_prime`, `kill_jacobi`).
* **Tail bound.** WLOG r ∈ Q. Then r·∏Q' = num P, so r ≤ num P ≤ N' (`tail_bound`).
* **Root search.** If c ∈ {α, β} is fully factored, every r has r·c + M' = u² with u ≡ ±√M' (mod c).
  So listing u = u₀ + kc for k < K covers every r < K²c − 1. Taking K²c − 1 ≥ N' closes the base.

Pipeline, all 49,961 bases:

| Step | Script | Killed | Fully factored → closed by root search | Still open |
|---|---|---:|---:|---:|
| Trial division to 10⁵ + Jacobi of cofactor | `scripts/kill_case2.py` | 40,712 | – | 9,249 |
| ECM, 40-bit smoothness | `scripts/ecm_case2.py` | 5,667 | 1,378 | 2,204 |
| ECM, 60-bit smoothness | `scripts/ecm_case2.py` | 918 | 235 | **1,051** |

The root search (`scripts/roots_case2.py`) uses K up to 3,502 and finds 0 hits. That closes
48,910 bases for every r. Bonfioli's pipeline, which has no ECM step, leaves 3,698 at this point.

For the 1,051 open bases (`data/case2_ecm60_open.txt`) the range of r is split at B = 2.2·10¹²:

* **r ≤ B: Legendre sieve** (`search/qsieve.c`). For odd p ∈ R', r·α + M' ≡ r·N' (mod p), so
  (r | p) = (N' | p) for all 58 odd p ∈ R'. Also both values must be squares mod 64. A wheel modulo
  64·3·5·…·23 lists the allowed residues (1,140,480 of 7.1·10⁹), and the other 50 primes are tested
  one after another. The sieve does not need r to be prime. About 3.5·10⁸ candidates per base; ~7 s.
  Checked against a numpy reference (identical lists when only 3 extra primes are used).
  Independently, `search/sixty.c` (mode 4) checks every prime r ≤ 10¹⁰ on these bases, with different
  filters: 4.78·10¹¹ pairs, 0 survivors. Mode 2 checks every prime r ≤ 10⁷ on all 49,961 bases:
  3.3·10¹⁰ pairs, 0 survivors.
* **r > B: Stage A** (`scripts/window_prep.py`, `search/mitm2.c`). With r ∈ Q and A = Σ_P 1/p,
  A(Σ' − A) = 1 − ρ where ρ = ∏Q'²/M' = A/r < Σ'/B. So A lies in a window of width about
  ρ/√(Σ'² − 4) next to the root of X(Σ' − X) = 1, or in its mirror image Σ' − window. A Schroeppel–Shamir
  meet-in-the-middle over 4 quarters of R' lists every P ⊆ R' with A in the window. Then the exact
  identity num P·num Q' = ∏Q'(∏P − ∏Q') is tested modulo two primes near 2⁶¹, for P and for R' \ P.
  Windows are widened by 10⁻¹³; a double-precision sum of 59 terms is off by less than 1.3·10⁻¹⁴.
  A median base has about 2·10⁷ subsets in the window; ~1 min per base.
  * Validation: the search finds the planted solution in the Cambie example with 1. On n = 24 random
    primes it gives exactly the subset counts of a brute force.
  * The chunked `mitm2.c` agrees with the heap-based `mitm.c`, except for subsets whose exact sum lies
    within 2.6·10⁻¹⁶ of a window edge. That is double rounding, far inside the 10⁻¹³ margin.

Results for the 1,051 open bases:

* **r ≤ 2.2·10¹²:** done. 369,383,422,881 wheel candidates, **0 survivors**
  (`data/qsieve_2.2e12_part*.txt`).
* **r > 2.2·10¹² (Stage A):** done. 27,322,719,897 subsets in the windows were tested on both sides:
  **0 hits** (`data/stageA_2.2e12_part*.txt`). Part i covers lines 263i + 1 … of
  `data/stageA_windows_2.2e12.txt` (part 3: lines 790–1051). Each base takes about 1 min on one core,
  4.5 h on 4 cores in total.

**Conclusion.** Every set of 60 primes fails, for every size of the largest prime. So **no solution has
exactly 60 primes, and every solution has |P ∪ Q| ≥ 61.** This independently reproduces Bonfioli's
result with separate code and partly different methods. That includes the Stage-A step, which
Bonfioli's Lean development assumes as the hypothesis `StageAList`. Trust in our version rests on:

* the C and Python programs and the cross-checks described above;
* double-precision sums, protected by a 10⁻¹³ margin on every window;
* a probabilistic identity test modulo two primes near 2⁶¹. A false "no" is impossible: a true
  solution satisfies the identity modulo every prime.

It is not formally verified.

Compared with Bonfioli: the same reduction, but independent code, an ECM step (1,051 open bases instead of
3,698), a Legendre wheel sieve instead of a q-sieve, and a 4-way meet in the middle at ρ ≤ Σ'/2.2·10¹²
instead of ρ ≤ 2⁻⁴⁰. Our pipeline is not formalised in Lean, apart from the three lemmas above.

## 8. Bounded searches at levels 61–64 (every prime ≤ X)

`search/bounded.c` lists every set S of exactly k primes, all ≤ X, with Σ_S 1/p > 2. Each set gets the
necessary **Legendre condition (L)**: for every odd p ∈ S, ∏_{t∈S, t≠p} t is a quadratic residue mod p.
The reason is that N ± 2M ≡ ∏_{t≠p} t ≢ 0 (mod p), and both must be squares.

* (L) is about 60 independent bit conditions, so it leaves essentially nothing. The bits are stored
  as vectors over GF(2), so testing a set is a few word operations.
* The last two primes are matched by a hash join on the masked vectors.
* Mass pruning uses doubles with a margin of 10⁻¹². The list is therefore a superset of the sets
  with Σ > 2. At k = 60, X = 1000 it holds one extra set, with sum 2 − 1.25·10⁻¹³.
* Survivors would go to the exact square test, `scripts/check_bounded.py`.

Checks:

* k = 59, X = 797 gives exactly the 49,961 sets of §2.
* k = 60, X = 1000 gives 347,478,580 sets, which is `earlier_runs/Erdos307_Range_Extension` plus the
  one set above.
* The filter agrees with a Python implementation on 20,000 random sets. 804 of them pass, so the
  accepting side is exercised.
* With a lowered threshold (env `THRESH`), the list of sets and the list of (L)-survivors are
  identical to a Python brute force in 6 cases. These go through both the plain path and the
  hash-join path.
* The 4 shards add up to the unsharded total.

| k | X | sets with Σ 1/p > 2 | pass (L) | time (4 cores) |
|---:|---:|---:|---:|---:|
| 61 | 450 | 18,487,014,488 | 0 | 22 s |
| 62 | 450 | 689,256,277,624 | 0 | 17.5 min |
| 62 | 500 | 3,359,771,989,520 | 0 | 65 min |
| 63 | 420 | 707,396,174,812 | 0 | 32 min |
| 64 | 400 | 236,259,606,954 | 0 | 18 min |

So no solution has exactly 62 primes all ≤ 500, exactly 63 primes all ≤ 420, or exactly 64 primes all
≤ 400. Earlier runs covered every size only with every prime ≤ 359. Level 61 is covered far more
strongly by Bonfioli: every 61-prime solution has its largest prime above 10⁸. Our k = 61 row is only
a cross-check.

The X = 500 run at level 62 checked about 3.4·10¹² sets (106·10⁹ DFS nodes) in 65 min on 4 cores.
That is 4.9× the sets of X = 450 and 3.7× the time, faster than the earlier extrapolation of 4–5 h.
Going much further needs the core/tail structure of §9.

## 9. Core/tail search at level 62: no solution with all primes ≤ 10⁵

`search/coretail.c` extends §8 at level 62 from "all primes ≤ 500" to **all primes ≤ B = 100,000**.

**Split.** Write S = C ∪ T, where C = S ∩ {p ≤ 500} is the core and T is the set of the j primes of S
in (500, B], the tail. j = 0 is the X = 500 row of §8. A 62-set has j ≤ 7: the 54 smallest
primes plus the 8 smallest primes above 500 have reciprocal sum below 2, and the program finds 0
cores for j = 8. Mass also forces small primes into every core. For example, every core with j = 1
contains all primes ≤ 67, and every core with j = 4 contains all primes ≤ 97.

**The tail is solved, not listed.** For the core primes p ∈ C, condition (L) of §8 reads

    Σ_{t∈T} V[t] = Σ_{c∈C} L[c]   on the coordinates of C,

where V[t] ∈ GF(2)^94 records the Legendre symbols (t | p) for the odd primes p ≤ 500. So for each core
the tail must solve an XOR equation with j unknowns.

* The core is enumerated depth-first, with mass pruning that uses the j smallest possible tail
  primes.
* The first j − 2 tail primes are looped over, with mass pruning.
* The last tail prime is found by a hash lookup. The key is the bits of the forced small primes,
  and the bucket holds tail primes in increasing order, so the mass bound is a cut-off.
* The last two tail primes are found either by that loop or, when it is cheaper, by scanning one
  bucket of a table of all 45.1 million pairs of tail primes. That table is keyed by the XOR of
  their signatures on the first 25 odd primes. A core that lacks one of those 25 primes uses the
  loop instead.
* (L) at the tail primes themselves is checked on every hit.
* Survivors would go to `scripts/check_bounded.py`.

Checks (`scripts/validate_coretail.sh`, with `bounded.c` as the reference):

* **Counts.** For k = 60, core ≤ 300, B = 1000, the core/tail counts over all j plus `bounded 60 300`
  add up to exactly the 347,478,580 sets of `bounded 60 1000`.
* **Survivors.** With a lowered threshold, so that (L)-survivors exist, the union over all j of the
  core/tail survivors plus the j = 0 survivors equals the survivor list of `bounded k B`:
  * k = 20, core ≤ 80, B = 400, threshold 1.68: 430 survivors, identical;
  * k = 20, core ≤ 150, B = 400, threshold 1.70: 11 survivors, identical.

  This was repeated with hash widths 2, 3, 5, 10 and pair-key widths 9, 12, so that the hash
  lookup, the pair table (more than 200,000 uses, with and without a mass restriction) and the
  linear fallback are all exercised.
* **Level-62 cores.** For every j = 1, …, 7 the number of level-62 cores in the table below equals
  the `bounded` count of sets of 62 − j primes ≤ 500 with sum > 2 − (the reciprocals of the j
  smallest primes above 500).

Results, all with 0 survivors (none even passes (L) at the core primes):

| j | cores | time (4 cores) |
|---:|---:|---:|
| 1 | 539,899,194,525 | 47 min |
| 2 | 64,618,897,300 | 71 min |
| 3 | 5,272,084,253 | 56 min |
| 4 | 281,752,146 | 27 min |
| 5 | 7,679,356 | 4.6 min |
| 6 | 81,553 | 9 s |
| 7 | 103 | 3 s |
| 8 | 0 | – |

Total: 610,079,689,236 cores, about 3.4 h on 4 cores. Outputs are in `data/coretail/`.

So, together with §8: **no solution of #307 has exactly 62 primes, all ≤ 100,000.** This is
computer-assisted and uses the Legendre filter only, so no exact square test was ever needed. The number of
(core, tail) sets is about 10¹⁶–10¹⁷. "sets" in the outputs counts them exactly except for pairs
found through the pair table under a mass restriction (reported as "uncounted"). The condition
has about 60 bits, so finding nothing is the expected outcome.

**Why not B = 10⁶ with this program.** (§10 reaches 10⁶ by deferring these cases to a bulk join.) The cost is set by the 1.8·10⁸ cores of 60 primes ≤ 500 whose reciprocal sum
already exceeds 2. For those, any pair of tail primes satisfies the mass condition. At B = 10⁵ the
pair table holds all 4.5·10⁷ pairs. At B = 10⁶ it would need 3·10⁹ pairs (24 GB), and the loop
over the smaller tail prime costs about 100 CPU-hours for j = 2 alone. Pushing much further needs
the large primes treated as in Bonfioli's level-61 work, for example with the Legendre sieve of §7 per core,
rather than listed.

## 10. Level 62 up to 10⁶: the largest prime in (10⁵, 10⁶]

§9 covers every 62-set with all primes ≤ 10⁵. `search/ctjoin.c` covers the rest up to B₂ = 10⁶: the
sets whose **largest prime lies in S₂ = (10⁵, 10⁶]**. The split is the same as in §9, with the core
being the primes ≤ 500 and the tail the j primes above 500. The new constraint is that the largest
tail prime is in S₂. That constraint is also a strong mass condition: the other 61 primes must sum
to more than 2 − 1/100003.

**Tail search.**

* The first j − 2 tail primes are looped over, with mass pruning that assumes the last prime is at
  least 100003.
* j = 1: one hash lookup in S₂ per core.
* For the last two tail primes a < b with b ∈ S₂, the state is handled in one of two ways:
  * if the range of a is short (at most LOOPMAX = 500), a is looped over and b is found by lookup;
  * otherwise the state (core, earlier tail primes, need, target vector) is **deferred**.
* Deferred states are collected in batches of 1.2·10⁷. Each batch is indexed by its target bits on
  the first 28 odd primes, and joined in one pass against all pairs (a, b), b ∈ S₂. That is
  about 5.4·10⁹ pairs per pass.
* The pass is cache-blocked. The key space is split into 2¹⁰ blocks by its top bits. For a fixed
  block and a fixed a, the b whose key lands in the block form one contiguous run of S₂ sorted by
  signature. This made a pass 5–7 times faster (about 15 s instead of 90 s).
* Every match on the 28 key bits is checked in full: start index, mass, all core coordinates, and
  then (L) at the tail primes.
* A state whose core lacks one of the 28 key primes is looped over instead (counted as
  "fallback").

Checks (`scripts/validate_ctjoin.sh`): for each j, the (L)-survivors of `ctjoin` with (B₁, B₂] must
equal the survivors of `coretail` with B = B₂ minus those with B = B₁.

* k = 10, core ≤ 30, (1000, 5000], threshold 1.35: 1,160,100 survivors, identical. This includes
  10 with j = 1 and 6,473 with j = 2.
* k = 20, core ≤ 80, (250, 400], threshold 1.68: 346 survivors, identical.

These were run with tiny batches (7–1000 states, so that up to 34,000 join passes run in the middle
of the depth-first search), tiny loop limits (0–5), 3–6 key bits and 2–5 block bits. So the join,
the blocking, the loop path and the fallback are all exercised. For every j, the level-62 core
count equals the `bounded.c` count at the exact threshold.

Results (0 survivors for every j; 19 sets passed (L) at the core primes and failed it at a tail prime):

| j | cores | deferred states | join passes | wall time (4 cores) |
|---:|---:|---:|---:|---:|
| 1 | 48,986,539,796 | – | – | ≈ 28 min |
| 2 | 4,524,154,636 | 269,495,656 | 36 | ≈ 12 min |
| 3 | 272,998,764 | 4,351,040,894 | 549 | ≈ 65 min |
| 4 | 8,960,311 | 144,655,793 | 14 | 7 min |
| 5 | 128,724 | 163,144 | 4 | 20 s |
| 6 | 288 | 0 | 0 | < 1 s |
| 7 | 0 | – | – | – |

Total: 53,792,782,519 cores and 4,765,355,487 deferred states, about 2 h on 4 cores. Only 39 deferred
states (all at j = 2) lacked a key prime and were looped over instead. One j = 3 shard was rerun with
a smaller batch (4·10⁶) after the first attempt was killed for lack of memory. One j = 2 shard and
the j = 1 run were restarted after a worker restart. Each shard's output is complete (one DONE
line each). Outputs: `data/coretail/k62_X0500_B100000-1000000_*`.

So, with §8 and §9: **no solution of #307 has exactly 62 primes, all ≤ 1,000,000** (computer-assisted,
Legendre filter only).
