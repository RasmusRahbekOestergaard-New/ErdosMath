# Erdős Problem 307: notes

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

So every two-element completion comes from a divisor u of (X₀Y₀)², with u ≡ −bX₀ (mod D). The
factorisation of (X₀Y₀)² is known, so nothing needs to be factored. But a solution needs some u to
satisfy a congruence mod D, and D = X₀Y₀(1 − A₀B₀) is huge unless A₀B₀ is already extremely close to 1.
Adding one element p to P changes D to pD − bX₀, and adding q to Q changes D to qD − aY₀. Keeping D
small means choosing elements greedily, as in Sylvester's sequence. The examples with 1 work this way:
P₀ = Q₀ = ∅ has D = 1. Without 1, the first 59+ elements push D up to about X₀Y₀ ≥ 10¹¹⁰.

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

* 60 elements: all 60 primes below some bound with Σ > 2 (no large prime). The square test applies to
  the set alone, so this is the same kind of enumeration as for 59, just larger. Then 60 with one
  large prime r, where the square test becomes r·(N' ± 2M') + M' = □ for the 59-prime base (N', M'),
  i.e. two simultaneous square conditions on r.
* Contribute `card_ge_60` to google-deepmind/formal-conjectures (Erdős 307), and post the "≥ 59 vs
  ≥ 60" remark and §3 on the erdosproblems.com forum.
