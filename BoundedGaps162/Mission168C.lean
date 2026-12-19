import Mathlib

/-!
# Draft mission statements, layer C (the sieve): pairing limits and the one-hit criterion

The paper's Lemmas 2.3, 2.4 and 2.10 are cited from OpenAI, *Improved short gaps between primes*
(Aug 2026), Section 3, Definition 3.1, Lemma 3.2 and Propositions 3.4–3.5. They are stated here in
that notation. Statements only, except the elementary criterion at the end.
-/

namespace Gaps168

open Finset Real Filter
open scoped Classical

/-- `w₀ = log log log x` and `W = ∏_{p ≤ w₀} p`. -/
noncomputable def Wmod (x : ℝ) : ℕ := primorial ⌊Real.log (Real.log (Real.log x))⌋₊

/-- `B_x = φ(W)/W · log x`. -/
noncomputable def Bx (x : ℝ) : ℝ := ((Wmod x).totient : ℝ) / Wmod x * Real.log x

/-- `B_R = ρ B_x`. -/
noncomputable def BR (ρ x : ℝ) : ℝ := ρ * Bx x

/-- `R_m`: tuples with squarefree product, coprime to `W`, no prime factor above `R^ζ`, `R = x^ρ`. -/
def InRm {m : ℕ} (ρ ζ x : ℝ) (r : Fin m → ℕ) : Prop :=
  Squarefree (∏ j, r j) ∧ (∏ j, r j).Coprime (Wmod x) ∧
    ∀ p ∈ (∏ j, r j).primeFactors, (p : ℝ) ≤ (x ^ ρ) ^ ζ

/-- Tuples with all coordinates in `[1, T]`. -/
def boxT (m T : ℕ) : Finset (Fin m → ℕ) := Fintype.piFinset fun _ => Icc 1 T

/-- The cutoff `T = ⌊R^S⌋`. -/
noncomputable def cutT (ρ S x : ℝ) : ℕ := ⌊(x ^ ρ) ^ S⌋₊

/-- Definition 3.1: a diagonal array, with sup bound `M` and support `∏ r ≤ R^S`, extended by
zero off `R_m`. -/
def IsDiagonalArray {m : ℕ} (ρ ζ M S x : ℝ) (y : (Fin m → ℕ) → ℝ) : Prop :=
  (∀ r, |y r| ≤ M) ∧ (∀ r, y r ≠ 0 → InRm ρ ζ x r ∧ ((∏ j, r j : ℕ) : ℝ) ≤ (x ^ ρ) ^ S)

/-- Eq. (3.2): `λ_d(y) = B_R^{-m} ∏ μ(dⱼ) dⱼ · Σ_{dⱼ ∣ rⱼ} y_r / ∏ φ(rⱼ)`. -/
noncomputable def lam {m : ℕ} (ρ S x : ℝ) (y : (Fin m → ℕ) → ℝ) (d : Fin m → ℕ) : ℝ :=
  BR ρ x ^ (-(m : ℝ)) * (∏ j, ((ArithmeticFunction.moebius (d j) : ℝ) * d j)) *
    ∑ r ∈ (boxT m (cutT ρ S x)).filter (fun r => ∀ j, d j ∣ r j),
      y r / ∏ j, ((r j).totient : ℝ)

/-- Eq. (3.3): `⟨y, z⟩_{R,m} = B_R^{-m} Σ_r y_r z_r / ∏ φ(rⱼ)`. -/
noncomputable def pairR {m : ℕ} (ρ S x : ℝ) (y z : (Fin m → ℕ) → ℝ) : ℝ :=
  BR ρ x ^ (-(m : ℝ)) * ∑ r ∈ boxT m (cutT ρ S x), y r * z r / ∏ j, ((r j).totient : ℝ)

/-- Eq. (3.6): `A_y(n) = Σ_{dⱼ ∣ n + hⱼ} λ_d(y)`. -/
noncomputable def Asum {k : ℕ} (H : Fin k → ℕ) (ρ S x : ℝ) (y : (Fin k → ℕ) → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Fintype.piFinset (fun j => (n + H j).divisors), lam ρ S x y d

/-- Eq. (3.6): `B_{z,i}(n)`, the same with coordinate `i` omitted (`k = m + 1`). -/
noncomputable def Bsum {m : ℕ} (H : Fin (m + 1) → ℕ) (i : Fin (m + 1)) (ρ S x : ℝ)
    (z : (Fin m → ℕ) → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Fintype.piFinset (fun j => (n + H (i.succAbove j)).divisors), lam ρ S x z d

/-- Summation `Σ'`: `x ≤ n < 2x`, `n ≡ b₀ (mod W)`. -/
noncomputable def primed (x : ℝ) (b0 : ℕ) : Finset ℕ :=
  (Ico ⌈x⌉₊ ⌈2 * x⌉₊).filter fun n => n ≡ b0 [MOD Wmod x]

/-- A finite tuple of shifts is admissible. -/
def AdmissibleTuple {k : ℕ} (H : Fin k → ℕ) : Prop :=
  Function.Injective H ∧ ∀ p : ℕ, p.Prime → ∃ a < p, ∀ j, H j % p ≠ a

/-- Admissible choice of `b₀(x)`: `(b₀ + hᵢ, W) = 1` for all `i`. -/
def GoodB0 {k : ℕ} (H : Fin k → ℕ) (b0 : ℝ → ℕ) : Prop :=
  ∀ x, ∀ j, (b0 x + H j).Coprime (Wmod x)

/-- Proposition 3.4 (Maynard, Lemma 5.1): if `2ρS < 1` then
`Σ' A_y(n)² = C̄_x (‖y‖² + o(1))`, `C̄_x = (x/W) B_R^{-k}`, uniformly in bounded arrays. -/
theorem ordinary_square {k : ℕ} (H : Fin k → ℕ) (hH : AdmissibleTuple H) (hk : 2 ≤ k)
    (ρ ζ M S : ℝ) (hρ : 0 < ρ) (hζ : 0 < ζ) (hρζ : ρ * ζ < 1) (hS : 0 < S) (h2 : 2 * ρ * S < 1)
    (b0 : ℝ → ℕ) (hb0 : GoodB0 H b0) (y : ℝ → (Fin k → ℕ) → ℝ)
    (hy : ∀ x, IsDiagonalArray ρ ζ M S x (y x)) :
    Tendsto (fun x : ℝ =>
        (∑ n ∈ primed x (b0 x), Asum H ρ S x (y x) n ^ 2) / (x / Wmod x * BR ρ x ^ (-(k : ℝ))) -
          pairR ρ S x (y x) (y x)) atTop (nhds 0) := by
  sorry

/-- The moduli `Qᵢ(y, z)` of Eq. (3.10): `W ∏ [dⱼ, eⱼ]` over compatible pairs with pairwise
coprime `[dⱼ, eⱼ]` and nonzero coefficients. -/
noncomputable def compatibleModuli {m : ℕ} (ρ S x : ℝ) (y z : (Fin m → ℕ) → ℝ) : Finset ℕ :=
  (((boxT m (cutT ρ S x)) ×ˢ (boxT m (cutT ρ S x))).filter fun de =>
      lam ρ S x y de.1 ≠ 0 ∧ lam ρ S x z de.2 ≠ 0 ∧
        Pairwise fun a b => (Nat.lcm (de.1 a) (de.2 a)).Coprime (Nat.lcm (de.1 b) (de.2 b))).image
    fun de => Wmod x * ∏ j, Nat.lcm (de.1 j) (de.2 j)

/-- `P_I`: the product of the primes up to `R^ζ` (it contains the primes dividing `W`). -/
noncomputable def PI (ρ ζ x : ℝ) : ℕ := primorial ⌊(x ^ ρ) ^ ζ⌋₊

/-- `Δ(c_x; a mod q)` for the primes in `[x, 2x)`. -/
noncomputable def primeDisc (x : ℝ) (q a : ℕ) : ℝ :=
  (((Ico ⌈x⌉₊ ⌈2 * x⌉₊).filter fun n => n.Prime ∧ n ≡ a [MOD q]).card : ℝ) -
    (((Ico ⌈x⌉₊ ⌈2 * x⌉₊).filter fun n => n.Prime ∧ n.Coprime q).card : ℝ) / q.totient

/-- Proposition 3.5, prime case (Eq. (3.12)): under the discrepancy hypothesis (3.11) on
`Qᵢ(y, z) ⊆ [1, x^θ]`, `Σ' 1_P(n + hᵢ) B_{y,i}(n) B_{z,i}(n) = P_x (⟨y, z⟩ + o(1))` with
`P_x = x / (φ(W) log x) · B_R^{-(k-1)}`. -/
theorem prime_pairing {m : ℕ} (H : Fin (m + 1) → ℕ) (hH : AdmissibleTuple H) (hm : 1 ≤ m)
    (i : Fin (m + 1)) (ρ ζ M S θ : ℝ) (hρ : 0 < ρ) (hζ : 0 < ζ) (hρζ : ρ * ζ < 1) (hS : 0 < S)
    (hθ : θ < 1) (b0 : ℝ → ℕ) (hb0 : GoodB0 H b0) (y z : ℝ → (Fin m → ℕ) → ℝ)
    (hy : ∀ x, IsDiagonalArray ρ ζ M S x (y x)) (hz : ∀ x, IsDiagonalArray ρ ζ M S x (z x))
    (hQ : ∀ x, ∀ q ∈ compatibleModuli ρ S x (y x) (z x), (q : ℝ) ≤ x ^ θ)
    (hdisc : ∀ L : ℝ, 0 < L → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ, a.Coprime (PI ρ ζ x) →
      ∑ q ∈ compatibleModuli ρ S x (y x) (z x), |primeDisc x q a| ≤ C * x / Real.log x ^ L) :
    Tendsto (fun x : ℝ =>
        (∑ n ∈ primed x (b0 x), (if (n + H i).Prime then 1 else 0) *
            Bsum H i ρ S x (y x) n * Bsum H i ρ S x (z x) n) /
          (x / ((Wmod x).totient * Real.log x) * BR ρ x ^ (-(m : ℝ))) -
          pairR ρ S x (y x) (z x)) atTop (nhds 0) := by
  sorry

/-! ## The one-hit criterion (elementary; proved at upload) -/

/-- If for every large `x` some nonnegative weight on `[x, 2x)` has
`Σ w(n) (Σᵢ 1_P(n + hᵢ) − 1) > 0`, then some `n ∈ [x, 2x)` has two prime shifts. -/
theorem two_prime_shifts_of_weight (H : Finset ℕ)
    (h : ∀ᶠ x in atTop, ∃ w : ℕ → ℝ, (∀ n, 0 ≤ w n) ∧
      0 < ∑ n ∈ Ico x (2 * x),
        w n * (((H.filter fun h => (n + h).Prime).card : ℝ) - 1)) :
    ∀ᶠ x in atTop, ∃ n, x ≤ n ∧ n < 2 * x ∧ 2 ≤ (H.filter fun h => (n + h).Prime).card := by
  filter_upwards [h] with x ⟨w, hw, hpos⟩
  by_contra hno
  push Not at hno
  have : ∑ n ∈ Ico x (2 * x), w n * (((H.filter fun h => (n + h).Prime).card : ℝ) - 1) ≤ 0 := by
    apply Finset.sum_nonpos
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hc := hno n hn.1 hn.2
    have : ((H.filter fun h => (n + h).Prime).card : ℝ) - 1 ≤ 0 := by
      have : (H.filter fun h => (n + h).Prime).card ≤ 1 := by omega
      have : ((H.filter fun h => (n + h).Prime).card : ℝ) ≤ 1 := by exact_mod_cast this
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (hw n) this
  linarith

end Gaps168
