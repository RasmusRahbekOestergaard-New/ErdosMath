# Exact missing-prime sampling for Erdős problem 307

This experiment fixes disjoint prime cores P,Q0 with 125 primes each, and calculates the only rational number r that could make Q=Q0 union {r} a 126-prime partner. It is reproducible anchored sampling, not an exhaustive search or a proof of nonexistence.

## Exact completion formula

Let x=sum(1/p for p in P), y=sum(1/q for q in Q0). Then

\[
x(y+1/r)=1 \quad\Longrightarrow\quad r=\frac{x}{1-xy}.
\]

If xy>=1, no positive r can complete the pair. Otherwise r must be an integer >=2, fresh (absent from both cores), and prime.

For efficient exact arithmetic, let K be the product of the 250 core primes and H=sum(K/p) over their union. For the selected P, let X=sum(K/p for p in P). Then x=X/K and y=(H-X)/K, so

\[
r=\frac{XK}{K^2-X(H-X)}.
\]

The native sampler computes this with GMP integers. Every random-swap update preserves side cardinalities and is periodically checked by recomputing X independently from its membership mask. No floating-point identity tolerance is used.

## Input families and biases

There are 1600 random-walk unions and 16 separate guided unions. Every union consists of 250 distinct primes. All 1616 unions are distinct, including across phases. The side P always contains 2. The core Q0 has 125 odd primes. Both cores together contain 3.

The generator uses eight configurations (pool size, number of smallest primes anchored):

- (500,30), (500,60)
- (1000,40), (1000,70)
- (2000,56), (2000,80)
- (5000,60), (5000,90)

The largest pool prime is 48611. Anchoring small primes makes near-unit reciprocal products more accessible than uniform sampling of entirely large primes. It also deliberately biases the experiment. Other core families, larger core primes, different side sizes and arbitrary candidates are outside this sample. The calculated r has no imposed prime ceiling, but the sampled core sets are bounded by these pools.

## Native random-walk phase

Each union receives 2500 proposals. A proposal exchanges one P prime other than 2 with one Q0 prime. A separate exact membership-mask set rejects repeated core pairs within a union. Distinct input unions ensure that counted core pairs cannot repeat across unions. The successive states are dependent random-walk states, not statistically independent samples.

The seed is 307125126. Native std::shuffle/distribution details can depend on the compiler and standard library; byte-identical trajectories require the same implementation. The recorded input unions are fixed, so the exact checked families are reproducible with the supplied environment and seed.

## Guided phase

For each guided union whose total reciprocal mass exceeds 2, the equation x(H/K-x)=1 has two real boundary roots. Exact large-integer square-root calculations locate those boundaries at 100-bit fixed-point scale.

A few single swaps put the core partition near one boundary. Thirty-six disjoint swap pairs then preserve the 125/125 core cardinalities. Their possible flip contributions are split into two halves of 18 pairs. Each half has 262144 partial subset sums. Binary searches select up to 128 promising combinations near the boundary. All selected core pairs receive an exact integer completion test.

The 100-bit weights are selection heuristics, not proof bounds for the whole candidate space. The 8388608 generated partial sums and 4194304 subset-sum queries are NOT counts of fully checked Erdős candidates. Only the 2026 distinct exact core-pair checks are included in the experiment total.

## Primality handling

A computed rational r is not a prime candidate until its reduced denominator is 1 and r>=2. The native code then checks freshness and uses GMP mpz_probab_prime_p. A positive probable-prime result would require independent primality certification before a mathematical solution claim. The guided code has a corresponding conditional Sympy check, with large positive results also treated as candidates requiring certification.

In this experiment no integer r>=2 occurred in either phase. Therefore no fresh-integer primality tests were actually reached, and no solution or probable-prime candidate is claimed.

Official GMP reference: https://gmplib.org/manual/Number-Theoretic-Functions

## Reproduce

The native phase requires a C++17 compiler and GMP development headers/libraries. Python uses its standard library; Sympy is only consulted if a fresh integer appears in the guided phase (none did here).

```sh
python generate_inputs.py
g++ -O3 -std=c++17 -Wall -Wextra random_completions.cpp -lgmpxx -lgmp -o random_completions
./random_completions --steps 2500 --seconds 180 --output random_results.json
python guided_completions.py
python validate_results.py
```

The native and guided runs both completed their finite sampling plans. Completing a sampling plan is not exhaustive mathematical coverage. No process remains running. The smoke-check phase overlaps the main native sample and is not included in the main counts.

## Independent verification

validate_results.py verifies all input values by independent trial division on the distinct prime values. It verifies all 1616 input unions are different, checks the native aggregate and per-configuration counters, reconstructs all 2026 guided core pairs from masks, and recomputes their outcomes using separate P and Q0 product/numerator calculations. This is a different representation from the shared K,X,H calculation.

It also checks 24 saved largest-completion examples using independent fractions.Fraction sums, verifying the exact displayed completion fractions and the identity x(y+1/r)=1. Those are rational completions; their nonintegral r values are not solutions of the original prime problem.

This is exact computational sampling, not a Lean-certified search. It has not produced a new general restriction or ruled out other huge-prime completions.
