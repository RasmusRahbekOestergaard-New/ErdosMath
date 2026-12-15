# Brown–Ozawa: Theorem 2.6.8, Proposition 3.3.7 and Section 4.1

Lean files written by Rasmus Rahbek Østergaard with assistance from ChatGPT, on results from
N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations* (AMS, 2008).
Unlike [`BrownOzawa/`](../BrownOzawa), they target Prove2Me's environment (Lean v4.33.1, Mathlib
`0df444a`), so they are a separate Lake project. Each file is self-contained; every theorem uses
only `propext`, `Classical.choice` and `Quot.sound`.

| File | Book | Main results |
|---|---|---|
| [`BrownOzawa268.lean`](BrownOzawa268.lean) | Theorem 2.6.8, Følner ⇒ positive definite approximation | `positive`: g ↦ \|F ∩ gF\| / \|F\| is positive definite; `approximate`, `folner_to_positive_definite` (countable groups, sequences), `folner_to_net` (any group, nets): a Følner group has finitely supported positive definite functions u with u(1) = 1 tending to 1 pointwise |
| [`BrownOzawa337.lean`](BrownOzawa337.lean) | Proposition 3.3.7, maximal tensor product | `universal`: a dense completion D of A ⊙ B carrying the maximal norm (specified as the least upper bound over all \*-homomorphisms into C\*-algebras of the same universe) extends every \*-homomorphism uniquely; `characterization`: the converse; `commuting`: commuting \*-homomorphisms α, β give a unique ψ with ψ(a ⊗ b) = α(a)β(b) |
| [`BrownOzawa41.lean`](BrownOzawa41.lean) | Section 4.1, the canonical expectation on a discrete crossed product | on the skew group ring A[G]: the adjoint is an involution reversing products (when the action commutes with \*), the expectation E is A-bimodular, recovers Fourier coefficients, satisfies Parseval and is faithful; on an abstract completion (`FourierModel`: dense image, continuous coefficient maps): E is bimodular, positive, unital, every coefficient is contractive, and E is faithful iff Fourier coefficients determine elements |
| [`BrownOzawa419.lean`](BrownOzawa419.lean) | Proposition 4.1.9, the canonical expectation on the reduced crossed product | builds A ⋊_r G as the norm closure of the regular representation on ℓ²(G, H) for a faithful ρ : A → 𝔹(H), with continuous Fourier coefficients that separate points; `proposition419`: there is exactly one completely positive E : A ⋊_r G → A with E(x) = x₁ on finite sums, and it is unital, A-bimodular, contractive, faithful and G-equivariant |
| [`BrownOzawa517.lean`](BrownOzawa517.lean) | Theorem 5.1.7, the amenable-action conditions only (not the C\*-exactness clauses) | `compact_iff_beta`: G acts amenably on some compact Hausdorff space iff it acts amenably on βG; `beta_iff_approx`, `compact_iff_approx`: both are equivalent to an approximation criterion on G itself; `orbit_extension`, `pullback` |

`BrownOzawa41.lean` proves the Section 4.1 results for any `FourierModel`; `BrownOzawa419.lean` constructs the
reduced crossed product and applies them. `BrownOzawa419.lean` repeated the whole of `BrownOzawa41.lean`
verbatim; here it imports that file instead, and is otherwise unchanged.

```sh
lake exe cache get && lake build
```

All of it is on Prove2Me, all proved, as the packages
[`brown-ozawa-extra`](../prove2me/brown-ozawa-extra), [`brown-ozawa-419`](../prove2me/brown-ozawa-419) and [`brown-ozawa-517`](../prove2me/brown-ozawa-517).
