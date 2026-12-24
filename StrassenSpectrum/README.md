# Strassen's spectral theory of tensors: flattening ranks are spectral points

Not an Erdős problem. A building block for the Prove2Me mission *Arithmetic tensor geometry —
planar spectral functionals and the two-error bound*, whose open statements rely on Strassen's
asymptotic spectrum of tensors.

Strassen's duality theorem itself (asymptotic restriction and asymptotic rank are characterised by
the spectral points) is already proved on Prove2Me (`mme_duality`, `GraphTensorCP.theorem_2_20`), and
multiplicativity of flattening ranks is `GraphTensorCP_flatteningRank_kron`. What was missing was the
statement that the flattening ranks are actual points of the spectrum, which was open on Prove2Me as
`AsymSpecConn.flatRank_mem_spectrum`. This folder proves it, together with additivity of every
flattening rank under direct sums.

No `sorry` and no `native_decide`; every theorem uses only `propext`, `Classical.choice` and
`Quot.sound`. Build with `lake exe cache get && lake build` (Lean 4.33.1, the same Mathlib commit as
the other folders and as Prove2Me's default environment).

| Result | Declaration | Content |
|---|---|---|
| **Flattening ranks are spectral points** | `StrassenSpectrum.flatRank_mem_spectrum` | for every field `F`, `k ≥ 2` and leg `i`, the `i`-flattening rank `R_i` is a monotone semiring homomorphism `S_F → ℝ≥0` on `k`-tensors up to equivalence (Strassen's gauge points) |
| **Additivity along any split** | `StrassenSpectrum.flatteningRank_add` | for every split `σ` of the legs, `FR_σ(X ⊕ Y) = FR_σ(X) + FR_σ(Y)` |
| Additivity, leg `i` | `StrassenSpectrum.flatRank_add` | `R_i(X ⊕ Y) = R_i(X) + R_i(Y)` |
| Multiplicativity, leg `i` | `StrassenSpectrum.flatRank_kron` | `R_i(X ⊠ Y) = R_i(X) · R_i(Y)` (a self-contained proof; the general-split version is on Prove2Me) |
| Normalisation | `flatRank_zeroObj`, `flatRank_diagObj` | `R_i(0) = 0`, `R_i(⟨r⟩) = r` |

## Definitions

`Definitions/` holds unchanged copies of the public Prove2Me definitions the statements are written
against (`MME.TensorObj`, `MME.TensorQ` with Strassen's restriction preorder, `MME.flatteningRank`,
`AsymSpecConn.Spectrum`, `AsymSpecConn.flatRank`, …), so that the solutions type-check exactly as on
the platform.

## Proofs

* **Two flattenings, one rank.** For `t ∈ A ⊗ B` the maps `A* → B` and `B* → A` defined by `t` satisfy
  `g(Φ f) = f(Ψ g)`, so `Φ*` is `Ψ` up to the evaluation isomorphism and both have the same rank.
  Hence `FR_σ(X)` is the rank of the *transposed flattening* `(⨂_{Sᶜ} V)* → ⨂_S V`, and for a single
  leg `i` it is the dimension of the `i`-support, the range of the contraction `(⨂_{j≠i} V_j)* → V_i`.
* **Additivity.** The transposed flattening of `X ⊕ Y` sends `φ` to
  `J(Ψ_X(φ ∘ ι_X), Ψ_Y(φ ∘ ι_Y))`, where `J : ⨂_S V × ⨂_S W → ⨂_S (V × W)` is injective (left inverse
  from the projections, using that `S` is nonempty). Choosing `φ = ψ ∘ π_X + χ ∘ π_Y` (and that `Sᶜ` is
  nonempty, so the cross terms vanish) shows its range is exactly `J(range Ψ_X × range Ψ_Y)`.
* **Multiplicativity (leg `i`).** Pure functionals `⨂_j (g_j ⊗ h_j)` span the dual of
  `⨂_{j≠i}(V_j ⊗ W_j)` (Mathlib's `PiTensorProduct.submodule_span_eq_top` plus `dualDistribEquiv`), and
  contracting `X ⊠ Y` against one gives the tensor product of the two contractions. So the `i`-support
  of `X ⊠ Y` is `supp_i(X) ⊗ supp_i(Y)` inside `V_i ⊗ W_i`, of dimension `R_i(X) R_i(Y)` (flatness over a
  field).
* **Spectral point.** Monotonicity is `MME.flatteningRank_mono`; `R_i(1) = R_i(⟨1⟩) = 1` by
  `MME.flatteningRank_diag`; additivity and multiplicativity descend to the quotient `S_F`.

## On Prove2Me

Uploaded on 24 December 2026 (public, tags `asymptotic-spectrum`, `strassen-duality`); both proofs accepted.

| Theorem | Prove2Me | |
|---|---|---|
| `AsymSpecConn.flatRank_mem_spectrum` | [6530ee01](https://prove2.me/theorems/6530ee01-b6dd-4acd-9511-2c21be19b8b5) | was open (Vrana–Zuiddam campaign); now Proved |
| `StrassenSpectrum.flatteningRank_add` | [72bcc789](https://prove2.me/theorems/72bcc789-1ee9-59fd-89af-a6c4f27d79a5) | new statement |

`flatRank_kron` was not uploaded: multiplicativity along any split is already on Prove2Me as `GraphTensorCP_flatteningRank_kron`.
