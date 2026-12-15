# Brown–Ozawa: Theorem 2.6.8, Proposition 3.3.7 and Section 4.1

Three Lean files written by Rasmus Rahbek Østergaard with assistance from ChatGPT, on results from
N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations* (AMS, 2008).
Unlike [`BrownOzawa/`](../BrownOzawa), they target Prove2Me's environment (Lean v4.33.1, Mathlib
`0df444a`), so they are a separate Lake project. Each file is self-contained; every theorem uses
only `propext`, `Classical.choice` and `Quot.sound`.

| File | Book | Main results |
|---|---|---|
| [`BrownOzawa268.lean`](BrownOzawa268.lean) | Theorem 2.6.8, Følner ⇒ positive definite approximation | `positive`: g ↦ \|F ∩ gF\| / \|F\| is positive definite; `approximate`, `folner_to_positive_definite` (countable groups, sequences), `folner_to_net` (any group, nets): a Følner group has finitely supported positive definite functions u with u(1) = 1 tending to 1 pointwise |
| [`BrownOzawa337.lean`](BrownOzawa337.lean) | Proposition 3.3.7, maximal tensor product | `universal`: a dense completion D of A ⊙ B carrying the maximal norm (specified as the least upper bound over all \*-homomorphisms into C\*-algebras of the same universe) extends every \*-homomorphism uniquely; `characterization`: the converse; `commuting`: commuting \*-homomorphisms α, β give a unique ψ with ψ(a ⊗ b) = α(a)β(b) |
| [`BrownOzawa41.lean`](BrownOzawa41.lean) | Section 4.1, the canonical expectation on a discrete crossed product | on the skew group ring A[G]: the adjoint is an involution reversing products (when the action commutes with \*), the expectation E is A-bimodular, recovers Fourier coefficients, satisfies Parseval and is faithful; on an abstract completion (`FourierModel`: dense image, continuous coefficient maps): E is bimodular, positive, unital, every coefficient is contractive, and E is faithful iff Fourier coefficients determine elements |

The Section 4.1 results on completions are proved for any `FourierModel`; the reduced crossed
product itself is not constructed here.

```sh
lake exe cache get && lake build
```

All of it is on Prove2Me, all proved, as the
[`brown-ozawa-extra`](../prove2me/brown-ozawa-extra) package.
