import Mathlib

/-!
# Draft mission statements, layer D (distribution of primes): the first, fully precise part

From Song–Yue, *Bounded Gaps Between Primes: An Upper Bound of 168*, ePrint 2026/3342,
Definitions 2.5–2.7 and Lemmas 2.8 and 2.22. Statements only.
-/

namespace Gaps168

open Finset Real
open scoped Classical

/-- Definition 2.5: `Q` is `r`-fold `Y`-densely divisible. Order zero imposes nothing; at order
`r + 1`, for all `j + k = r` and `1 ≤ t ≤ Y Q` there is a factorization `Q = a b` with
`t / Y ≤ b ≤ t`, `a` of order `j` and `b` of order `k`. -/
def DenselyDivisible : ℕ → ℝ → ℕ → Prop
  | 0, _, _ => True
  | r + 1, Y, Q => ∀ j k : ℕ, j + k = r → ∀ t : ℝ, 1 ≤ t → t ≤ Y * Q →
      ∃ a b : ℕ, Q = a * b ∧ t / Y ≤ b ∧ (b : ℝ) ≤ t ∧
        DenselyDivisible j Y a ∧ DenselyDivisible k Y b
termination_by r => r
decreasing_by all_goals omega

/-- Definition 2.7: the primes of `J` that are `≡ a (mod q)`, minus `1/φ(q)` times the primes
of `J` coprime to `q`. -/
noncomputable def primeDiscrepancy (J : Finset ℕ) (q a : ℕ) : ℝ :=
  ((J.filter fun n => n.Prime ∧ n ≡ a [MOD q]).card : ℝ) -
    ((J.filter fun n => n.Prime ∧ n.Coprime q).card : ℝ) / (q.totient : ℝ)

/-- Definition 2.7: the parameter ranges for orders `r = 1, 2, 3`. -/
def LevelParams : ℕ → ℝ → ℝ → Prop
  | 1, ω, δ => 108 * ω + 30 * δ < 1
  | 2, ω, δ => 280 * ω + 80 * δ < 3
  | 3, ω, δ => 240 * ω + 80 * δ < 3
  | _, _, _ => False

/-- Lemma 2.8, first half: Bombieri–Vinogradov for prime counts in subintervals of `[x, 2x)`. -/
def BVSubintervals : Prop :=
  ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ m M : ℕ, x ≤ m → m ≤ M → (M : ℝ) ≤ 2 * x →
    ∑ q ∈ Icc 1 ⌊x ^ (1 / 2 - ε)⌋₊,
        (⨆ a ∈ (range q).filter (fun a => a.Coprime q), |primeDiscrepancy (Ico m M) q a|) ≤
      C * x / Real.log x ^ A

/-- Lemma 2.8, second half: level `x^(1/2 + 2ω)` on `r`-fold `x^δ`-densely divisible divisors
of any squarefree `P`, for one class `a` coprime to `P`, uniformly in `P`, `a` and the subinterval. -/
def DenselyDivisibleLevel (r : ℕ) (ω δ : ℝ) : Prop :=
  ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ P : ℕ, Squarefree P → ∀ a : ℕ,
    a.Coprime P → ∀ m M : ℕ, x ≤ m → m ≤ M → (M : ℝ) ≤ 2 * x →
      ∑ q ∈ P.divisors.filter
          (fun q => DenselyDivisible r (x ^ δ) q ∧ (q : ℝ) ≤ x ^ (1 / 2 + 2 * ω - ε)),
        |primeDiscrepancy (Ico m M) q a| ≤ C * x / Real.log x ^ A

theorem bv_subintervals : BVSubintervals := by
  sorry

/-- Lemma 2.8 (Zhang, Polymath8a, as cited from OpenAI's preprint). -/
theorem densely_divisible_level (r : ℕ) (ω δ : ℝ) (hω : 0 < ω) (hδ : 0 < δ)
    (h : LevelParams r ω δ) : DenselyDivisibleLevel r ω δ := by
  sorry

/-- Lemma 2.22: complete sums with phase `(r u + s a u⁻¹)/q` over units, by Weil's bound. -/
theorem weil_inverse_sums : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (a r s : ℤ), 0 < q → Squarefree q →
    IsCoprime a q →
      ‖∑ u ∈ (range q).filter (fun u => u.Coprime q), Complex.exp (2 * π * Complex.I *
          (((r * (u : ZMod q) + s * a * (u : ZMod q)⁻¹).val : ℝ) / q))‖ ≤
        C * (q.divisors.card : ℝ) ^ C * Real.sqrt q * (Nat.gcd (Int.gcd r s) q : ℝ) := by
  sorry

/-! ## Coefficient sequences (Polymath8a, Definition 2.5, as used in Definition 2.15) -/

/-- Divisor-bounded: `‖α n‖ ≤ C₀ τ(n)^C₀ (log x)^C₀`. -/
def CoeffBound (C₀ x : ℝ) (α : ℕ →₀ ℂ) : Prop :=
  ∀ n, ‖α n‖ ≤ C₀ * (n.divisors.card : ℝ) ^ C₀ * Real.log x ^ C₀

/-- Supported at scale `N`, up to the factor `c`. -/
def AtScale (c N : ℝ) (α : ℕ →₀ ℂ) : Prop :=
  ∀ n ∈ α.support, N / c ≤ n ∧ (n : ℝ) ≤ c * N

/-- Discrepancy of a finitely supported sequence in the class `a mod q`. -/
noncomputable def seqDiscrepancy (α : ℕ →₀ ℂ) (q a : ℕ) : ℂ :=
  (∑ n ∈ α.support, if n ≡ a [MOD q] then α n else 0) -
    (∑ n ∈ α.support, if n.Coprime q then α n else 0) / (q.totient : ℂ)

/-- Discrepancy of the Dirichlet convolution `α ∗ β` in the class `a mod q`. -/
noncomputable def bilinDiscrepancy (α β : ℕ →₀ ℂ) (q a : ℕ) : ℂ :=
  (∑ m ∈ α.support, ∑ n ∈ β.support, if m * n ≡ a [MOD q] then α m * β n else 0) -
    (∑ m ∈ α.support, ∑ n ∈ β.support, if (m * n).Coprime q then α m * β n else 0) /
      (q.totient : ℂ)

/-- Siegel–Walfisz with auxiliary coprimality: for all `q, r, a` and `A > 0`, the restriction of
`β` to `(n, r) = 1` has discrepancy `≤ C_SW(A) τ(qr)^C₀ N (log x)^(-A)`. -/
def SiegelWalfiszCond (CSW : ℝ → ℝ) (C₀ x N : ℝ) (β : ℕ →₀ ℂ) : Prop :=
  ∀ q r a : ℕ, 1 ≤ q → 1 ≤ r → ∀ A : ℝ, 0 < A →
    ‖seqDiscrepancy (β.filter fun n => n.Coprime r) q a‖ ≤
      CSW A * ((q * r).divisors.card : ℝ) ^ C₀ * N / Real.log x ^ A

/-- Definition 2.16: the dense-divisor parameter ranges for orders `r = 1, 2, 3`. -/
def BilinearParams : ℕ → ℝ → ℝ → ℝ → Prop
  | 1, ω, δ, σ => 68 * ω + 14 * δ < 1 ∧ 54 * ω + 15 * δ + 5 * σ < 1
  | 2, ω, δ, σ => 68 * ω + 14 * δ < 1 ∧ 56 * ω + 16 * δ + 4 * σ < 1
  | 3, ω, δ, σ => 72 * ω + 24 * δ < 1 ∧ 48 * ω + 16 * δ + 4 * σ < 1 ∧ 64 * ω + 20 * δ + 2 * σ < 1
  | _, _, _, _ => False

/-- The dense-divisor bilinear estimate of Lemma 2.17 (Definition 2.15 ranges): uniformly in
divisor-bounded `α, β` at scales `M, N` with `MN ≍ x`, `x^(1/2-σ) ≪ N ≪ x^(1/2)` and `β`
Siegel–Walfisz, the sum over `r`-fold `x^δ`-densely divisible `q ∣ P`, `q ≤ x^(1/2+2ω-ε)`, of
the discrepancy of `α ∗ β` saves every power of `log x`. -/
def BilinearLevel (r : ℕ) (ω δ σ : ℝ) : Prop :=
  ∀ (A ε c C₀ : ℝ) (CSW : ℝ → ℝ), 0 < A → 0 < ε → 1 ≤ c → 0 ≤ C₀ → ∃ C : ℝ,
    ∀ x : ℝ, 2 ≤ x → ∀ (M N : ℝ) (α β : ℕ →₀ ℂ),
      x ^ (1 / 2 - σ) / c ≤ N → N ≤ c * x ^ (1 / 2 : ℝ) → x / c ≤ M * N → M * N ≤ c * x →
      CoeffBound C₀ x α → CoeffBound C₀ x β → AtScale c M α → AtScale c N β →
      SiegelWalfiszCond CSW C₀ x N β →
      ∀ P : ℕ, Squarefree P → ∀ a : ℕ, a.Coprime P →
        ∑ q ∈ P.divisors.filter
            (fun q => DenselyDivisible r (x ^ δ) q ∧ (q : ℝ) ≤ x ^ (1 / 2 + 2 * ω - ε)),
          ‖bilinDiscrepancy α β q a‖ ≤ C * x / Real.log x ^ A

/-- Lemma 2.17, dense-divisor part (Polymath8a Theorem 2.8, Type I/II). -/
theorem bilinear_type_I_II (r : ℕ) (ω δ σ : ℝ) (hω : 0 < ω) (hω' : ω < 1 / 12) (hδ : 0 < δ)
    (hδ' : δ < 1 / 4 + ω) (hσ : 0 < σ) (hσ' : σ < 1 / 2) (h : BilinearParams r ω δ σ) :
    BilinearLevel r ω δ σ := by
  sorry

/-! ## Type III (Lemma 2.20) -/

/-- A smooth coefficient at scale `N`: `ψ n = g (n / N)` with `g` smooth, supported in
`[1/c, c]`, and `k`-th derivative bounded by `D k (log x)^(D k)`. -/
def SmoothAt (c N x : ℝ) (D : ℕ → ℝ) (ψ : ℕ →₀ ℂ) : Prop :=
  ∃ g : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ (∀ t, g t ≠ 0 → 1 / c ≤ t ∧ t ≤ c) ∧
    (∀ k t, ‖iteratedDeriv k g t‖ ≤ D k * Real.log x ^ D k) ∧ ∀ n, ψ n = g (n / N)

/-- Dirichlet convolution of finitely supported sequences. -/
noncomputable def dconv (α β : ℕ →₀ ℂ) : ℕ →₀ ℂ :=
  ∑ m ∈ α.support, ∑ n ∈ β.support, Finsupp.single (m * n) (α m * β n)

/-- Lemma 2.20: three smooth factors on singly densely divisible moduli, with weight `τ(q)^C'`. -/
def TypeIII (ω δ σ : ℝ) : Prop :=
  ∀ (A C' ε c C₀ : ℝ) (D : ℕ → ℝ), 0 < A → 0 < C' → 0 < ε → 1 ≤ c → 0 ≤ C₀ → ∃ C : ℝ,
    ∀ x : ℝ, 2 ≤ x → ∀ (M N₁ N₂ N₃ : ℝ) (α ψ₁ ψ₂ ψ₃ : ℕ →₀ ℂ),
      x / c ≤ M * N₁ * N₂ * N₃ → M * N₁ * N₂ * N₃ ≤ c * x →
      (∀ N ∈ ({N₁, N₂, N₃} : Set ℝ), x ^ (2 * σ) / c ≤ N ∧ N ≤ c * x ^ (1 / 2 - σ)) →
      x ^ (1 / 2 + σ) / c ≤ N₁ * N₂ → x ^ (1 / 2 + σ) / c ≤ N₁ * N₃ →
      x ^ (1 / 2 + σ) / c ≤ N₂ * N₃ →
      CoeffBound C₀ x α → AtScale c M α →
      SmoothAt c N₁ x D ψ₁ → SmoothAt c N₂ x D ψ₂ → SmoothAt c N₃ x D ψ₃ →
      ∀ P : ℕ, Squarefree P → ∀ a : ℕ, a.Coprime P →
        ∑ q ∈ P.divisors.filter
            (fun q => DenselyDivisible 1 (x ^ δ) q ∧ (q : ℝ) ≤ x ^ (1 / 2 + 2 * ω)),
          (q.divisors.card : ℝ) ^ C' *
            ‖seqDiscrepancy (dconv (dconv (dconv α ψ₁) ψ₂) ψ₃) q a‖ ≤ C * x / Real.log x ^ A

/-- Lemma 2.20 (Polymath8a Theorem 2.8(v); expected to need Deligne's theorem). -/
theorem type_III_three_smooth (ω δ σ : ℝ) (hω : 0 < ω) (hω' : ω < 1 / 12) (hδ : 0 < δ)
    (hδ' : δ < 1 / 4 + ω) (hσ : 1 / 18 + 28 * ω / 9 + 2 * δ / 9 < σ) (hσ' : σ < 1 / 2) :
    TypeIII ω δ σ := by
  sorry

/-! ## The prime minorant (Definitions 2.30, 2.43–2.45, Lemma 2.31) -/

/-- `log_x p`. -/
noncomputable def lx (x : ℝ) (p : ℕ) : ℝ := Real.log p / Real.log x

/-- Discrepancy of `f` on `J` in the class `a mod q`. -/
noncomputable def funDiscrepancy (f : ℕ → ℝ) (J : Finset ℕ) (q a : ℕ) : ℝ :=
  (∑ n ∈ J.filter (fun n => n ≡ a [MOD q]), f n) -
    (∑ n ∈ J.filter (fun n => n.Coprime q), f n) / (q.totient : ℝ)

/-- The dyadic block `[x, 2x)` of integers. -/
noncomputable def block (x : ℝ) : Finset ℕ := Ico ⌈x⌉₊ ⌈2 * x⌉₊

/-- Classical (Bombieri–Vinogradov) level for an `x`-dependent weight on `[x, 2x)`. -/
def ClassicalLevelFor (f : ℝ → ℕ → ℝ) : Prop :=
  ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∑ q ∈ Icc 1 ⌊x ^ (1 / 2 - ε)⌋₊,
        (⨆ a ∈ (range q).filter (fun a => a.Coprime q), |funDiscrepancy (f x) (block x) q a|) ≤
      C * x / Real.log x ^ A

/-- Level `x^θ` on `r`-fold `x^δ`-densely divisible divisors of a squarefree `P`, one class. -/
def DenseLevelFor (f : ℝ → ℕ → ℝ) (r : ℕ) (θ δ : ℝ) : Prop :=
  ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ P : ℕ, Squarefree P → ∀ a : ℕ,
    a.Coprime P →
      ∑ q ∈ P.divisors.filter
          (fun q => DenselyDivisible r (x ^ δ) q ∧ (q : ℝ) ≤ x ^ (θ - ε)),
        |funDiscrepancy (f x) (block x) q a| ≤ C * x / Real.log x ^ A

/-- Definition 2.44: labelled factorizations `n = p₁p₂p₃p₄m`, all prime factors of `m` at least
`p₄`, with `.19038 ≤ α₄ < α₃ < α₂ < α₁ < .40481`, `α₁ + α₂ < .40481`, `α₂ + α₃ + α₄ > .59519`. -/
noncomputable def b1 (x : ℝ) (n : ℕ) : ℕ :=
  if x ≤ n ∧ (n : ℝ) < 2 * x then
    ((n.divisors ×ˢ n.divisors ×ˢ n.divisors ×ˢ n.divisors).filter fun t =>
      let p₁ := t.1; let p₂ := t.2.1; let p₃ := t.2.2.1; let p₄ := t.2.2.2
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₄.Prime ∧ p₁ * p₂ * p₃ * p₄ ∣ n ∧
      (∀ p ∈ (n / (p₁ * p₂ * p₃ * p₄)).primeFactors, p₄ ≤ p) ∧
      0.19038 ≤ lx x p₄ ∧ lx x p₄ < lx x p₃ ∧ lx x p₃ < lx x p₂ ∧ lx x p₂ < lx x p₁ ∧
      lx x p₁ < 0.40481 ∧ lx x p₁ + lx x p₂ < 0.40481 ∧
      0.59519 < lx x p₂ + lx x p₃ + lx x p₄).card
  else 0

/-- Definition 2.45: labelled factorizations `n = p₂p₃p₄p₅p₆` with `.19038 ≤ αⱼ ≤ .23848`,
`α₃ < min(α₂, α₄)`, `α₂ + α₄ < .40481`, `α₂ + α₃ + α₅ > .59519`, `α₅ ≤ α₆`. -/
noncomputable def b2 (x : ℝ) (n : ℕ) : ℕ :=
  if x ≤ n ∧ (n : ℝ) < 2 * x then
    ((n.divisors ×ˢ n.divisors ×ˢ n.divisors ×ˢ n.divisors ×ˢ n.divisors).filter fun t =>
      let p₂ := t.1; let p₃ := t.2.1; let p₄ := t.2.2.1; let p₅ := t.2.2.2.1; let p₆ := t.2.2.2.2
      p₂.Prime ∧ p₃.Prime ∧ p₄.Prime ∧ p₅.Prime ∧ p₆.Prime ∧ p₂ * p₃ * p₄ * p₅ * p₆ = n ∧
      (∀ p ∈ ({p₂, p₃, p₄, p₅, p₆} : Finset ℕ), 0.19038 ≤ lx x p ∧ lx x p ≤ 0.23848) ∧
      lx x p₃ < min (lx x p₂) (lx x p₄) ∧ lx x p₂ + lx x p₄ < 0.40481 ∧
      0.59519 < lx x p₂ + lx x p₃ + lx x p₅ ∧ lx x p₅ ≤ lx x p₆).card
  else 0

/-- Lemma 2.31: the minorant `ϱ = 1_P − b` with `b = b₁ + b₂`. -/
noncomputable def minorant (x : ℝ) (n : ℕ) : ℝ :=
  (if n.Prime then 1 else 0) - ((b1 x n : ℝ) + b2 x n)

/-- Definition 2.30: the admissible `δ` ranges `D_r(w)`, with `σ = .09519`. -/
noncomputable def Dlevel (r : ℕ) (w : ℝ) : ℝ :=
  let σ : ℝ := 0.09519
  let Dc := min ((0.08856 - 7 * w) / 2) (0.1775 - 14 * w)
  match r with
  | 1 => min Dc (min ((1 - 68 * w) / 14) ((1 - 5 * σ - 54 * w) / 15))
  | 2 => min Dc (min ((1 - 68 * w) / 14) ((1 - 4 * σ - 56 * w) / 16))
  | 3 => min Dc (min ((1 - 72 * w) / 24) (min ((1 - 4 * σ - 48 * w) / 16)
      ((1 - 2 * σ - 64 * w) / 20)))
  | _ => 0

/-- Lemma 2.31 (Stadlmann-type minorant, as cited from OpenAI's preprint): the defect has mass
`(μ + o(1)) x / log x` with `0 ≤ μ ≤ 1/50000`, and `ϱ` satisfies the classical and the
densely divisible discrepancy estimates. -/
theorem prime_minorant :
    (∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 / 50000 ∧
      Filter.Tendsto (fun x : ℝ => (∑ n ∈ block x, ((b1 x n : ℝ) + b2 x n)) / (x / Real.log x))
        Filter.atTop (nhds μ)) ∧
    ClassicalLevelFor minorant ∧
    ∀ r ∈ ({1, 2, 3} : Finset ℕ), ∀ w δ : ℝ, 0 < w → w < 1 / 12 → 1 / 2 + 2 * w < 0.59519 →
      0 < δ → δ < min (Dlevel r w) (1 / 4 + w) → DenseLevelFor minorant r (1 / 2 + 2 * w) δ := by
  sorry

/-! ## Products of primes (Definition 2.47, Lemma 2.48) -/

/-- Definition 2.47: `n < x^u` is a product of distinct primes `p₁ ⋯ p_k` with
`x^(aᵢ) ≤ pᵢ ≤ x^(bᵢ)`. -/
def IsRestrictedProduct (k : ℕ) (a b : Fin k → ℝ) (u x : ℝ) (n : ℕ) : Prop :=
  (n : ℝ) < x ^ u ∧ ∃ p : Fin k → ℕ, Function.Injective p ∧ (∀ i, (p i).Prime) ∧
    (∀ i, x ^ a i ≤ p i ∧ (p i : ℝ) ≤ x ^ b i) ∧ ∏ i, p i = n

/-- Lemma 2.48 (Liu–Park–Song 2017, Theorem 3.2). -/
theorem restricted_products_level (k : ℕ) (a b : Fin k → ℝ) (u : ℝ) (hk : 1 ≤ k)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i) (hu : 0 < u) :
    ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      ∑ q ∈ Icc 1 ⌊x ^ (u / 2 - ε)⌋₊,
          (⨆ c ∈ (range q).filter (fun c => c.Coprime q),
            |funDiscrepancy (fun n => if IsRestrictedProduct k a b u x n then 1 else 0)
              (range ⌈x ^ u⌉₊) q c|) ≤
        C * x ^ u / Real.log x ^ A := by
  sorry

/-! ## The ordered minorant (Definitions 2.40–2.41, Lemma 2.42; Song–Yue 176, Lemmas 3.15–3.16)

Stated as an implication on an arbitrary family of squarefree moduli. The three inputs are taken
in a form at least as strong as the paper's (all Siegel–Walfisz coefficient pairs in the range),
so the implication is no stronger than the paper's claim. -/

/-- A family of squarefree moduli, depending on `x`. -/
structure ModFamily where
  Q : ℝ → Finset ℕ
  sqfree : ∀ x, ∀ q ∈ Q x, Squarefree q

/-- Every logarithmic saving for the discrepancy of the sequences `g x` on the family, in any
class coprime to all moduli. -/
def FamilyLevelSeq (F : ModFamily) (g : ℝ → ℕ →₀ ℂ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ, (∀ q ∈ F.Q x, a.Coprime q) →
    ∑ q ∈ F.Q x, ‖seqDiscrepancy (g x) q a‖ ≤ C * x / Real.log x ^ A

/-- Input (a): bilinear distribution when the shorter factor has exponent in `[lo, 1/2]` and both
factors are Siegel–Walfisz. -/
def FamilyBilinear (F : ModFamily) (lo : ℝ) : Prop :=
  ∀ (A c C₀ : ℝ) (CSW : ℝ → ℝ), 0 < A → 1 ≤ c → 0 ≤ C₀ → ∃ C : ℝ,
    ∀ x : ℝ, 2 ≤ x → ∀ (M N : ℝ) (α β : ℕ →₀ ℂ),
      x ^ lo ≤ N → N ≤ x ^ (1 / 2 : ℝ) → x / c ≤ M * N → M * N ≤ c * x →
      CoeffBound C₀ x α → CoeffBound C₀ x β → AtScale c M α → AtScale c N β →
      SiegelWalfiszCond CSW C₀ x M α → SiegelWalfiszCond CSW C₀ x N β →
      ∀ a : ℕ, (∀ q ∈ F.Q x, a.Coprime q) →
        ∑ q ∈ F.Q x, ‖bilinDiscrepancy α β q a‖ ≤ C * x / Real.log x ^ A

/-- Input (b): a smooth factor of length `N ≥ x^I` against a Siegel–Walfisz coefficient. -/
def FamilyLongSmooth (F : ModFamily) (I : ℝ) : Prop :=
  ∀ (A c C₀ : ℝ) (CSW : ℝ → ℝ) (D : ℕ → ℝ), 0 < A → 1 ≤ c → 0 ≤ C₀ → ∃ C : ℝ,
    ∀ x : ℝ, 2 ≤ x → ∀ (M N : ℝ) (α ψ : ℕ →₀ ℂ),
      x ^ I ≤ N → x / c ≤ M * N → M * N ≤ c * x →
      CoeffBound C₀ x α → AtScale c M α → SiegelWalfiszCond CSW C₀ x M α → SmoothAt c N x D ψ →
      ∀ a : ℕ, (∀ q ∈ F.Q x, a.Coprime q) →
        ∑ q ∈ F.Q x, ‖bilinDiscrepancy α ψ q a‖ ≤ C * x / Real.log x ^ A

/-- Input (c): three smooth factors with `x^(1-2c) ≤ Nᵢ ≤ x^c` and `NᵢNⱼ ≥ x^(1-c)`. -/
def FamilyThreeSmooth (F : ModFamily) (c' : ℝ) : Prop :=
  ∀ (A c C₀ : ℝ) (D : ℕ → ℝ), 0 < A → 1 ≤ c → 0 ≤ C₀ → ∃ C : ℝ,
    ∀ x : ℝ, 2 ≤ x → ∀ (M N₁ N₂ N₃ : ℝ) (α ψ₁ ψ₂ ψ₃ : ℕ →₀ ℂ),
      x / c ≤ M * N₁ * N₂ * N₃ → M * N₁ * N₂ * N₃ ≤ c * x →
      (∀ N ∈ ({N₁, N₂, N₃} : Set ℝ), x ^ (1 - 2 * c') ≤ N ∧ N ≤ x ^ c') →
      x ^ (1 - c') ≤ N₁ * N₂ → x ^ (1 - c') ≤ N₁ * N₃ → x ^ (1 - c') ≤ N₂ * N₃ →
      CoeffBound C₀ x α → AtScale c M α →
      SmoothAt c N₁ x D ψ₁ → SmoothAt c N₂ x D ψ₂ → SmoothAt c N₃ x D ψ₃ →
      ∀ a : ℕ, (∀ q ∈ F.Q x, a.Coprime q) →
        ∑ q ∈ F.Q x, ‖seqDiscrepancy (dconv (dconv (dconv α ψ₁) ψ₂) ψ₃) q a‖ ≤
          C * x / Real.log x ^ A

/-- `E_a`: squarefree products of five primes in `[x, 2x)` with every pair product below `x^a`. -/
def InEa (a x : ℝ) (n : ℕ) : Prop :=
  x ≤ n ∧ (n : ℝ) < 2 * x ∧ Squarefree n ∧ n.primeFactors.card = 5 ∧
    ∀ p ∈ n.primeFactors, ∀ p' ∈ n.primeFactors, p ≠ p' → ((p * p' : ℕ) : ℝ) < x ^ a

/-- The weight `1_P − 24·1_{E_a}` on `[x, 2x)`, as a finitely supported sequence. -/
noncomputable def orderedMinorant (a x : ℝ) : ℕ →₀ ℂ :=
  Finsupp.onFinset (block x)
    (fun n => if n ∈ block x then
      ((if n.Prime then 1 else 0) - (if InEa a x n then 24 else 0) : ℂ) else 0)
    (by intro n hn; by_contra h; simp [h] at hn)

/-- Lemma 2.42 (Song–Yue 176, Lemmas 3.15–3.16, after Sharifi's incidence companion). -/
theorem ordered_minorant (F : ModFamily) (ω a I c : ℝ) (hω : 0 < ω)
    (ha : 2 / 5 < a) (ha' : a < 5 / 12) (h1 : 1 / 10 < 1 - 2 * a) (h2 : 1 - 2 * a < 1 - I - a)
    (h3 : 1 - I - a < I) (h4 : I < a) (h5 : a < c) (h6 : c < 1 / 2)
    (h7 : 2 * I + 3 * a < 2) (h8 : 3 * I + 7 * a < 4) (h9 : 1 < 2 * I + a)
    (hθ : 1 / 2 + 2 * ω + a < 1)
    (hF : ∀ x, ∀ q ∈ F.Q x, (q : ℝ) ≤ x ^ (1 / 2 + 2 * ω))
    (hA : FamilyBilinear F a) (hB : FamilyLongSmooth F I) (hC : FamilyThreeSmooth F c) :
    FamilyLevelSeq F (orderedMinorant a) := by
  sorry

end Gaps168
