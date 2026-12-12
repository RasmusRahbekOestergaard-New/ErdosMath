# Erdős Problem 488 is false: a counterexample from smooth numbers

Nov 24, 2026 · \@Rasmus

## Summary

The inequality in [Erdős Problem 488](https://www.erdosproblems.com/488)
fails: there are a finite set A and integers m \> n ≥ max(A) for which
the density of multiples up to m is more than twice the density up to n.
The proof below shows such examples exist; it does not produce an
explicit one.

**The problem.** Let A be a finite set of positive integers, B the set
of positive integers divisible by at least one element of A, and b(x)
the number of elements of B in \[1, x\]. Erdős asked whether, for all
integers m \> n ≥ max(A),

\\frac{b(m)}{m} \< 2\\,\\frac{b(n)}{n}.

**The result.** Take A to be all 61-smooth integers in the interval (T,
67T − 1\] and n = 67T − 1. For some integer T, and m a suitable multiple
of lcm(A), the ratio of the two densities exceeds 2. The ratio exceeds
any bound below 67W/ln 67 ≈ 2.097 for infinitely many T.

**Status.** The problem\'s page listed it as open on 24 November 2026. A
[preprint by Zongmin Liu](https://zenodo.org/records/23439872) from
October 2026 states that counterexamples exist; this note is an
independent, self-contained argument and has not been peer reviewed.

## The construction

Call a positive integer *smooth* if none of its prime factors exceeds
61; the number 1 is smooth. There are 18 primes up to 61, and the next
prime is 67.

  -----------------------------------------------------------------------
  Symbol       Meaning
  ------------ ----------------------------------------------------------
  W            The product of (1 − 1/p) over the 18 primes p ≤ 61; W ≈
               0.131587

  Ψ(x)         The number of smooth integers in \[1, x\]

  s(k)         The smooth part of k: its largest smooth divisor

  T            Any integer ≥ 1 (the free parameter)

  n            67T − 1

  A            All smooth integers u with T \< u ≤ n

  g(T)         The number of elements of A

  f(T)         The sum of 1/u over all smooth u \> T (finite, by the
               Euler product)

  m            Any multiple of lcm(A) that exceeds n
  -----------------------------------------------------------------------

A is non-empty, because the smallest power of 2 above T is at most 2T ≤
n. By definition n ≥ max(A).

## Proof

The whole argument rests on one numerical fact: 67W ≈ 8.816 is larger
than 2 ln 67 ≈ 8.409. Exactly, W = 770527199232000/5855632691117327, and
ln 67 \< 4.2047.

### Step 1. Below n, B is exactly A

Let k ≤ n be a multiple of some u in A, say k = ut. Then t = k/u \< n/T
\< 67, so t ≤ 66 and every prime factor of t is at most 61. Hence k is
smooth and T \< u ≤ k ≤ n, so k is in A. Therefore b(n) = g(T).

### Step 2. B is the set of integers whose smooth part exceeds T

If k is in B, some smooth u \> T divides k, so s(k) ≥ u \> T.
Conversely, suppose s(k) \> T and let d be the smallest divisor of s(k)
that exceeds T. For a prime p dividing d, the divisor d/p is smaller
than d, so d/p ≤ T and d ≤ 61T ≤ n. Thus d is in A and divides k.

### Step 3. The density of B

For a smooth u, the integers with smooth part exactly u are the numbers
uj with j coprime to every prime up to 61. They have natural density
W/u. The complement of B is the disjoint union of these sets over smooth
u ≤ T, and the sum of 1/u over all smooth u equals 1/W. So B has natural
density

\\delta \\;=\\; 1 - W\\sum\_{\\substack{u \\le T\\\\ u\\
\\text{smooth}}}\\frac1u \\;=\\; W f(T).

Whether k lies in B depends only on k modulo lcm(A), so b(j lcm(A)) = j
b(lcm(A)) for every j ≥ 1; hence b(m) = δm exactly whenever m is a
multiple of lcm(A), and j can be taken large enough that m \> n. With
Step 1, the conjectured inequality fails for (A, n, m) as soon as

W\\,(67T-1)\\,f(T) \\;\>\\; 2\\,g(T). \\qquad (\\ast)

### Step 4. Some T satisfies (∗)

Suppose instead that (∗) fails for every integer T ≥ T₀. Extend the
notation to real τ ≥ 1: let f(τ) be the sum of 1/u over smooth u \> τ,
and G(τ) the number of smooth u with τ \< u ≤ 67τ.

For T ≤ τ \< T + 1 we have f(τ) = f(T), g(T) ≤ G(τ) and 67T − 1 \> 67τ −
68. So W(67τ − 68) f(τ) ≤ 2G(τ) for all real τ ≥ T₀. Because 2/(67W) ≈
0.2269 is smaller than 1/ln 67 ≈ 0.2378, there are a constant c \< 1/ln
67 and a τ₀ such that

\\tau f(\\tau) \\;\\le\\; c\\,G(\\tau) \\qquad \\text{for all real }
\\tau \\ge \\tau_0 .

Fix K \> 1 and X ≥ τ₀, take Y \> KX, divide the inequality by τ, and
integrate both sides over \[X, Y\]. All terms are non-negative, so sums
and integrals may be exchanged.

-   Left side. Each smooth u \> X contributes (min(u, Y) − X)/u, which
    is at least 1 − 1/K when KX \< u ≤ Y. So the left side is at least
    (1 − 1/K)(Ψ(Y) − Ψ(KX)).

-   Right side. Each smooth u contributes the dτ/τ-measure of the set of
    τ in \[X, Y\] with u/67 ≤ τ \< u. That is at most ln 67, and it is
    zero unless X \< u ≤ 67Y. So the right side is at most c ln 67
    (Ψ(67Y) − Ψ(X)).

Hence

\\Bigl(1-\\tfrac1K\\Bigr)\\bigl(\\Psi(Y)-\\Psi(KX)\\bigr) \\;\\le\\;
c\\,\\ln 67\\,\\bigl(\\Psi(67Y)-\\Psi(X)\\bigr).

Divide by Ψ(Y) and let Y → ∞. By the lemma below, Ψ(Y) → ∞ and
Ψ(67Y)/Ψ(Y) → 1, so 1 − 1/K ≤ c ln 67. Letting K → ∞ gives 1 ≤ c ln 67
\< 1, a contradiction. So (∗) holds for infinitely many T, and for each
of them the conjectured inequality fails.

### Lemma. Smooth numbers are sparse on a logarithmic scale

Ψ(67x)/Ψ(x) → 1 as x → ∞.

*Proof.* Every smooth u in (x, 67x\] is 2\^e v with v odd and smooth, v
≤ 67x. For each v there are at most 7 admissible exponents e, since 2\^e
must lie in an interval whose endpoints have ratio 67 \< 2\^7. The
number of odd smooth v ≤ 67x is at most the product over the 17 odd
primes p ≤ 61 of (1 + log(67x)/log p). So Ψ(67x) − Ψ(x) = O((log
x)\^17). On the other hand, Ψ(x) is at least the number of products of
prime powers p\^e with each p\^e ≤ x\^(1/18), which is at least a
positive constant times (log x)\^18. The ratio of the two tends to 0.

## Checks

An independent review found no error in any step, and every numerical
test agrees with the formulas; no test can reach an actual
counterexample, because the witness is too large.

**Independent review.** A separate Claude Fable 5.2 agent was given only
the statement and the proof and asked to referee it sceptically. Its
verdict was \"correct with minor gaps\". The gaps were points to spell
out (non-emptiness of A, the periodicity argument, the exchange of sum
and integral, the two counting bounds in the lemma); they are now
included above. It also noted that the same method refutes every
constant in place of 2, since Wq/ln q is unbounded over larger prime
sets. This is a model\'s review, not a human referee\'s.

**Numerical tests.**

  -----------------------------------------------------------------------
  Test                              Result
  --------------------------------- -------------------------------------
  67W \> 2 ln 67                    Verified in exact rational arithmetic
                                    by the reviewer; margin about 0.407

  Steps 1--3 against direct         Reviewer: 904 cases across five small
  counting over a full period       prime sets, all exact matches.
                                    Author: the cases with primes up to 3
                                    and up to 5 whose period was under 3
                                    million, all exact matches

  Ratio tends to Wq/ln q, primes up 1.014, 1.028, 1.037, 1.040, 1.042 at
  to 7 (limit 1.0485)               T = 10\^5, 10\^10, 10\^20, 10\^30,
                                    10\^40

  Ratio tends to Wq/ln q, primes up 1.024, 1.065, 1.086, 1.099 at T =
  to 13 (limit 1.151)               10\^4, 10\^8, 10\^12, 10\^16

  Ratio tends to Wq/ln q, primes up Reviewer: within 0.2% of the limit by
  to 3 and up to 5                  T near 10\^250
  -----------------------------------------------------------------------

The tests for small prime sets confirm the mechanism, not the
conclusion: for those sets the limit is below 2. For the 18 primes up to
61 the set A cannot be enumerated at any T where the ratio would exceed
2.

## Caveats and relation to earlier work

-   **Existence only.** The proof gives no explicit T. The ratio
    converges slowly (see the checks above), so the first T that works
    is expected to be far beyond 10\^100, and m, a multiple of lcm(A),
    is larger still. No concrete instance with ratio above 2 has been
    computed.

-   **Why searches miss it.** Exhaustive and random searches over about
    6 million sets with elements up to 900 found no violation; the
    largest ratio seen for a set with an element at most n/2 was 1.82.

-   **Threshold.** In this family the limiting ratio is Wq/ln q for the
    primes up to y and the next prime q. It is 1.985 for y = 59 and
    2.097 for y = 61, so 61 is the first value that works. Here n/min(A)
    is just under 67.

-   **Earlier work.** [Liu\'s
    preprint](https://zenodo.org/records/23439872) states that
    counterexamples exist, that the inequality first fails at some
    n/min(A) between 5 and 54.18, and that its lower bounds use bands of
    smooth numbers. Only its abstract was consulted, so it is not known
    whether the construction here coincides with one of his. The idea of
    using smooth numbers was taken from that abstract.

-   **The 1961 wording.** [Erdős\'s 1961 problem
    list](https://www.renyi.hu/~p_erdos/1961-22.pdf) states the question
    for integers *not* divisible by any element of A, which the
    problem\'s page treats as a likely misprint and for which simple
    counterexamples were already known. This note concerns the version
    with divisibility, as on the problem\'s page.
