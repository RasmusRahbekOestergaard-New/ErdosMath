# Theorems from homological algebra

Not an Erdős problem. Lean formalisations of standard results of homological algebra that, as
far as we could find, are neither in Mathlib nor on Prove2Me. (The snake lemma, the five and four
lemmas, the splitting lemma, Baer's criterion and the long exact homology sequence are already in
Mathlib, and the first five are also on Prove2Me as `FamousTheorems.*`.) Everything is stated for
modules over a ring, with exactness written as Mathlib's `Function.Exact`.

No `sorry` and no `native_decide`; every theorem uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`. Build with `lake exe cache get && lake build`
(Lean 4.33.1, the same Mathlib commit as the other folders). All declarations live in the
namespace `HomologicalAlgebraExtra`.

| Result | Declaration | Content |
|---|---|---|
| **Schanuel's lemma** | `schanuel` | `0 → K → P → M → 0`, `0 → K' → P' → M → 0` short exact with `P`, `P'` projective give `K × P' ≃ K' × P` |
| **horseshoe lemma** (one step) | `horseshoe` | for `0 → A → B → C → 0` short exact and surjections `PA ↠ A`, `PC ↠ C` with `PC` projective, there is a surjection `PA × PC ↠ B` making both squares commute, and `0 → ker → ker → ker → 0` is again short exact |
| **kernel–cokernel sequence** | `ker_coker_comp_exact` | `0 → ker f → ker (g∘f) → ker g → coker f → coker (g∘f) → coker g → 0` is exact |
| **3×3 lemma** | `nine_lemma_bottom`, `nine_lemma_top`, `nine_lemma_middle` | in a commutative 3×3 diagram with short exact columns, if two rows are short exact then so is the third (middle row: also needs `g₂ ∘ f₂ = 0`) |
| **Euler characteristic** | `sum_neg_one_pow_finrank_eq_homology` | for `0 → V₀ → ⋯ → Vₙ → 0` of finite-dimensional vector spaces, `∑ (-1)ⁱ dim Vᵢ = ∑ (-1)ⁱ dim Hⁱ` |

## Proofs

* **Schanuel** (`Schanuel.lean`): the pullback `X = P ×_M P'` surjects onto `P` with kernel
  `K'`; since `P` is projective this splits, so `X ≃ K' × P`. Symmetrically `X ≃ K × P'`.
* **Horseshoe** (`Schanuel.lean`): lift `πC` through `g` to `s : PC → B` and take
  `π(a, c) = f(πA a) + s c`. Surjectivity and the kernel sequence are direct chases.
* **Kernel–cokernel** (`KerCoker.lean`): a direct chase for each of the six places. The maps are
  the inclusion, `f`, `y ↦ [y]`, the map induced by `g`, and the projection
  `P ⧸ im(g∘f) → P ⧸ im g`.
* **3×3** (`NineLemma.lean`): element chases, one per row position.
* **Euler characteristic** (`EulerCharacteristic.lean`): rank–nullity `dim Vᵢ = dim im dᵢ +
  dim ker dᵢ` and `dim Hⁱ⁺¹ = dim ker dᵢ₊₁ − dim im dᵢ`, then induction on `n` with the boundary
  term `(-1)ⁿ dim im dₙ`, which vanishes since `dₙ = 0`. Mathlib defines
  `HomologicalComplex.eulerChar` and `homologyEulerChar` but does not prove they agree.
