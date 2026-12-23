# Classical theorems of complex analysis

Not an Erdős problem. Lean formalisations around the slogan "holomorphic implies (almost)
everything": one complex derivative on an open set already forces analyticity, and that rigidity
gives strong global consequences. As far as we could find, the results below other than the first
are not in Mathlib.

No `sorry` and no `native_decide`; every theorem uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`. Build with `lake exe cache get && lake build`
(Lean 4.33.1, the same Mathlib commit as the other folders). All declarations are in
`ComplexAnalysis/Holomorphic.lean` and `ComplexAnalysis/Classical.lean`, namespace `ComplexAnalysisExtra`.

| Result | Declaration | Content |
|---|---|---|
| holomorphic ⇒ everything | `holomorphic_implies_everything` | on an open `U`, a complex-differentiable `f` is analytic, `C^∞`, all `f⁽ⁿ⁾` are holomorphic, and `f` is the sum of its Taylor series on every disc in `U` (collects Mathlib facts) |
| **Casorati–Weierstrass** | `casorati_weierstrass` | if `f` is holomorphic on a punctured neighbourhood of `c` and not meromorphic at `c`, then `f(U \ {c})` is dense for every neighbourhood `U` of `c` |
| Liouville, polynomial growth | `exists_polynomial_of_norm_le` | an entire `f` with `‖f z‖ ≤ C (1 + ‖z‖)ⁿ` is a polynomial of degree `≤ n` |
| dense image | `dense_range_of_ne` | a non-constant entire function has dense image |
| — | `polynomial_eval_injective` | a complex polynomial that is injective on `ℂ` is `az + b` with `a ≠ 0` |
| **injective entire functions** | `injective_entire_iff_affine` | an entire `f` is injective iff `f z = a z + b` with `a ≠ 0` |
| injective ⇒ `f' ≠ 0` | `deriv_ne_zero_of_injOn` | a holomorphic function injective on an open set has nonvanishing derivative there |

`Classical.lean`:

| Result | Declaration | Content |
|---|---|---|
| **Schwarz–Pick** | `schwarz_pick` | a holomorphic `f : 𝔻 → 𝔻` satisfies `‖(f z − f w)/(1 − conj (f w) f z)‖ ≤ ‖(z − w)/(1 − conj w z)‖` |
| two fixed points | `eqOn_id_of_two_fixed_points` | a holomorphic `f : 𝔻 → 𝔻` fixing two distinct points is the identity |
| **Carathéodory's inequality** | `norm_deriv_le_two_mul_re` | `Re f > 0` on `𝔻` ⇒ `‖f'(0)‖ ≤ 2 Re f(0)` |
| **minimum modulus principle** | `eqOn_of_isMinOn_norm` | zero-free holomorphic `f` on a connected open `U` with `‖f‖` minimal at a point of `U` is constant |
| — (boundary form) | `exists_mem_frontier_isMinOn_norm` | on a bounded `U`, a zero-free `f` (holomorphic, continuous on the closure) has its minimum modulus on `∂U` |
| half-plane Liouville | `eq_of_re_mul_le`, `eq_of_re_le` | an entire function with values in a half-plane (e.g. `Re f ≤ b`) is constant |
| poles | `meromorphicAt_of_tendsto_cobounded` | an isolated singularity with `‖f‖ → ∞` is a pole (meromorphic, negative order) |
| polynomials at `∞` | `exists_polynomial_of_meromorphicAt_inv` | an entire `f` with `f(1/w)` meromorphic at `0` is a polynomial |
| proper entire maps | `exists_polynomial_of_tendsto_cobounded` | an entire `f` with `‖f z‖ → ∞` as `‖z‖ → ∞` is a polynomial |
| `f² + g² = 1` | `exists_cos_sin_of_sq_add_sq` | entire `f, g` with `f² + g² = 1` are `cos h, sin h` for an entire `h` |
| `‖f‖ ≤ ‖g‖` | `exists_eq_const_mul_of_norm_le` | entire `f, g` with `‖f‖ ≤ ‖g‖` satisfy `f = c g` |
| (helpers) | `exists_hasDerivAt_of_differentiable`, `exists_eq_exp_of_ne_zero` | entire functions have primitives; zero-free entire functions have entire logarithms |

Schwarz–Pick and the fixed-point theorem conjugate by the disc automorphisms
`mob a z = (z − a)/(1 − conj a z)`, using `|1 − ā z|² − |z − a|² = (1 − |a|²)(1 − |z|²)` and Mathlib's
Schwarz lemma (and, for fixed points, the maximum modulus principle on `g(u)/u`). The pole and
proper-map results reduce to Casorati–Weierstrass.


Proofs in brief.

* Casorati–Weierstrass: if `f(U \ {c})` misses a disc `B(w, ε)`, then `1/(f − w)` is bounded near
  `c`, so Riemann's removable singularity theorem extends it analytically to `c`, and
  `f = w + 1/(1/(f − w))` is meromorphic at `c`.
* Polynomial growth: Cauchy's estimate on circles of radius `R → ∞` kills `f⁽ᵏ⁾(0)` for `k > n`, and
  the Taylor series of an entire function converges everywhere.
* Injective entire: `f` is an open map. If `g(w) = f(1/w)` had an essential singularity at `0`,
  Casorati–Weierstrass would make `f({|z| > 1})` dense, so it would meet the open set
  `f(B(0, 1))`, contradicting injectivity. So `g` is meromorphic at `0`, which gives polynomial
  growth of `f`, so `f` is a polynomial; an injective polynomial `p` has `p − p(0) = a zᵐ` (its only
  root is `0`), and `m = 1` because `ζ = e^{2πi/m}` would give `p(ζ) = p(1)`.
* `f' ≠ 0`: if `f'(c) = 0`, write `f − f(c) = (z − c)ᵐ g` with `m ≥ 2`, `g(c) ≠ 0`; with an analytic
  `m`-th root `h` of `g/g(c)`, `f − f(c) = g(c) φᵐ` where `φ = (z − c) h` is open at `c`, and the
  two `φ`-preimages of `δ` and `ζδ` have the same `f`-value.

Uploaded to Prove2Me (public, tag `complex-analysis`): see
[`prove2me/complex-analysis`](../prove2me/complex-analysis). The polynomial-growth Liouville
theorem and `deriv_ne_zero_of_injOn` were already on Prove2Me
(`GlobalTheory.entire_exists_polynomial_of_poly_bound`, `AhlforsComplexAnalysis.deriv_ne_zero_of_injOn`),
so they were not uploaded again.
