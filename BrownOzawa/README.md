# Brown–Ozawa in Lean

Not an Erdős problem. Formalisation of results from N. P. Brown and N. Ozawa,
*C\*-Algebras and Finite-Dimensional Approximations* (AMS, 2008), on top of Mathlib.

Mathlib (December 2026) has C\*-algebras, the GNS construction and the definition of completely
positive maps (`CompletelyPositiveMap`, notation `A →CP B`), but none of the book's theorems. This
folder starts with chapter 1. Everything is proved with no `sorry`, using only the standard axioms
(see [`Audit.lean`](Audit.lean)).

## Stinespring's dilation theorem (Theorem 1.5.3)

> **Theorem** (`BrownOzawa.stinespring`). Let A be a unital C\*-algebra, H a Hilbert space and
> φ : A → 𝔹(H) completely positive. Then there are a Hilbert space K, a unital
> \*-representation π : A → 𝔹(K) and an operator V : H → K with φ(a) = V\* π(a) V for all a,
> ‖V‖² = ‖φ(1)‖, and π(A)VH spanning a dense subspace of K (minimality, Remark 1.5.5).

[`BrownOzawa/Stinespring.lean`](BrownOzawa/Stinespring.lean):

| Name | Statement |
|---|---|
| `sum_inner_map_star_mul_nonneg` | complete positivity in the form ∑ᵢⱼ ⟨ξᵢ, φ(bᵢ\*bⱼ)ξⱼ⟩ ≥ 0 |
| `PreStinespring φ`, `Stinespring φ` | the pre-Hilbert space and its completion K |
| `stinespringRep φ` | the representation π : A →⋆ₐ[ℂ] 𝔹(K) |
| `stinespringV φ` | V ξ = (1 ⊗ ξ)^ |
| `map_eq_adjoint_comp` | φ(a) = V\* π(a) V |
| `norm_stinespringV_sq` | ‖V‖² = ‖φ(1)‖ |
| `dense_span_rep_V` | π(A)VH is dense in K |
| `norm_map_le`, `norm_toContinuousLinearMap` | φ is bounded and ‖φ‖ = ‖φ(1)‖ |

### How the construction differs from the book

The book puts the semi-inner product ⟨a ⊗ ξ, b ⊗ η⟩ = ⟨ξ, φ(a\*b)η⟩ on the algebraic tensor
product A ⊙ H. Here it is put on the free vector space on A × H (`(A × H) →₀ ℂ`), which avoids
building a sesquilinear form on a tensor product. The tensor relations, such as
(a, ξ + η) = (a, ξ) + (a, η), then hold only up to null vectors, and they become equalities in the
completion, which identifies null vectors. The resulting Hilbert space is the same.

Positivity of the form is the one place complete positivity is used: the matrix [bᵢ\*bⱼ] is
R\*R for the matrix R with first row (b₁, …, bₙ), so φₙ([bᵢ\*bⱼ]) ≥ 0, and a positive operator
matrix N gives ∑ᵢⱼ ⟨ξᵢ, Nᵢⱼξⱼ⟩ ≥ 0. Boundedness of π(a) uses ‖a‖²1 − a\*a = c\*c.

## Schwarz inequality and multiplicative domains (Proposition 1.5.7, Definition 1.5.8)

For a contractive completely positive map φ : A → 𝔹(H) (contractive meaning ‖φ(1)‖ ≤ 1):

[`BrownOzawa/Schwarz.lean`](BrownOzawa/Schwarz.lean):

| Name | Statement |
|---|---|
| `schwarz` | φ(a)\*φ(a) ≤ φ(a\*a) (Schwarz inequality) |
| `map_mul_left_of_eq` | if φ(a\*a) = φ(a)\*φ(a) then φ(ba) = φ(b)φ(a) for all b (bimodule property) |
| `map_mul_right_of_eq` | if φ(aa\*) = φ(a)φ(a)\* then φ(ab) = φ(a)φ(b) for all b |
| `multiplicativeDomain` | A_φ = {a : φ(a\*a) = φ(a)\*φ(a), φ(aa\*) = φ(a)φ(a)\*} as a ⋆-subalgebra |
| `isClosed_multiplicativeDomain` | A_φ is norm closed, so a C\*-subalgebra |
| `map_mul_of_mem_multiplicativeDomain` | φ(ab) = φ(a)φ(b) and φ(ba) = φ(b)φ(a) for a ∈ A_φ |

The book states this for φ : A → B with any C\*-algebra B and passes to B ⊆ 𝔹(H) through a
faithful representation. Mathlib has no universal faithful representation yet, so the codomain
here is 𝔹(H). The proof is the book's: φ(a\*a) − φ(a)\*φ(a) = (π(a)V)\*(1 − VV\*)(π(a)V) with
‖V‖ ≤ 1. For the bimodule property, the book takes (1 − VV\*)^{1/2}; here the square root is
avoided by using P − P² ≥ 0 for P = 1 − VV\*, which gives ‖Py‖² ≤ ⟨Py, y⟩.

## Building

```
lake exe cache get
lake build
lake env lean Audit.lean
```
