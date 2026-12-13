/-
Primes in progressions: from Siegel–Walfisz and the prime number theorem to the major arcs.
-/
import ThreePrimes.MajorArcs
import ElliottHalberstam.SiegelTheorem

/-!
# `ψ(x; q, b)` against `x/φ(q)`

The Siegel–Walfisz theorem of the Elliott–Halberstam folder (`siegelWalfisz`) compares
`ψ(x; q, b)` with `ψ(x)/φ(q)`.  To compare with `x/φ(q)` we also need the prime number theorem
with an error term, which we take as a hypothesis here:

`PNTStatement`: for every `A > 0`, `|ψ(x) − x| ≤ C x / (log x)^A` for `x > 2`.

* `abs_psiMod_sub_le`: `|ψ(x; q, b) − x/φ(q)| ≤ C x/(log x)^A` for `x > 2` and `(b, q) = 1`;
* `exists_psiMod_uniform`: the same bound `C N/(log N)^A` for all `m ≤ N`;
* `exists_norm_S_sub_major_le`: on the major arcs,
  `|S(N, a/q + β) − (μ(q)/φ(q)) T(N, β)| ≤ φ(q) (C N/(log N)^A)(1 + 2π|β|N) + q log N`.
-/

open Finset ArithmeticFunction ElliottHalberstam Filter Asymptotics
open scoped ArithmeticFunction.Moebius

namespace ThreePrimes

/-- **The prime number theorem with an error term**: `ψ(x) = x + O(x/(log x)^A)` for every
`A > 0`. -/
def PNTStatement : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → |Chebyshev.psi x - x| ≤ C * x / Real.log x ^ A

theorem psiMod_le_psi (x : ℝ) (q : ℕ) (b : ZMod q) : psiMod x q b ≤ Chebyshev.psi x := by
  rw [psiMod, Chebyshev.psi, ← sum_filter_add_sum_filter_not (Ioc 0 ⌊x⌋₊)
    (fun n : ℕ ↦ ((n : ℕ) : ZMod q) = b)]
  have : 0 ≤ ∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n : ℕ ↦ ¬ ((n : ℕ) : ZMod q) = b), Λ n :=
    sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
  linarith

theorem psiMod_nonneg (x : ℝ) (q : ℕ) (b : ZMod q) : 0 ≤ psiMod x q b :=
  sum_nonneg fun _ _ ↦ vonMangoldt_nonneg

/-- `|ψ(x; q, b) − x/φ(q)| ≤ C x/(log x)^A` for `(b, q) = 1`, assuming the prime number theorem
with an error term. -/
theorem abs_psiMod_sub_le (hPNT : PNTStatement) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ q : ℕ, 1 ≤ q → ∀ b : ℕ, Nat.Coprime b q →
      |psiMod x q b - x / q.totient| ≤ C * x / Real.log x ^ A := by
  obtain ⟨C₁, hC₁, h₁⟩ := siegelWalfisz A hA
  obtain ⟨C₂, hC₂, h₂⟩ := hPNT A hA
  refine ⟨C₁ + C₂, by positivity, fun x hx q hq b hb ↦ ?_⟩
  have : NeZero q := ⟨by omega⟩
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  set u : (ZMod q)ˣ := ZMod.unitOfCoprime b hb
  have hu : ((u : ZMod q)) = (b : ZMod q) := ZMod.coe_unitOfCoprime b hb
  have hE : |psiMod x q b - Chebyshev.psi x / q.totient| ≤ EPsi x q := by
    rw [← hu]
    exact le_ciSup (f := fun a : (ZMod q)ˣ ↦ |psiMod x q a - Chebyshev.psi x / q.totient|)
      (Set.finite_range _).bddAbove u
  have h1 := (hE.trans (h₁ x hx q hq))
  have h2 : |Chebyshev.psi x / q.totient - x / q.totient| ≤ C₂ * x / Real.log x ^ A := by
    rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < q.totient)]
    exact (div_le_self (abs_nonneg _) hφ).trans (h₂ x hx)
  calc |psiMod x q b - x / q.totient|
      ≤ |psiMod x q b - Chebyshev.psi x / q.totient| +
          |Chebyshev.psi x / q.totient - x / q.totient| := abs_sub_le _ _ _
    _ ≤ C₁ * x / Real.log x ^ A + C₂ * x / Real.log x ^ A := add_le_add h1 h2
    _ = (C₁ + C₂) * x / Real.log x ^ A := by ring

/-- The bound of `abs_psiMod_sub_le`, uniformly for `m ≤ N`. -/
theorem exists_psiMod_uniform (hPNT : PNTStatement) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : ℕ, 1 ≤ q → ∀ b : ℕ, Nat.Coprime b q →
      ∀ m ≤ N, |psiMod m q b - m / q.totient| ≤ C * N / Real.log N ^ A := by
  obtain ⟨C₀, hC₀, h₀⟩ := abs_psiMod_sub_le hPNT hA
  -- `8 √N ≤ N / (log N)^A` eventually
  have ho := isLittleO_log_rpow_rpow_atTop (r := A) (s := (1 / 2 : ℝ)) (by norm_num)
  have hb := ho.def (c := 1 / 8) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((tendsto_natCast_atTop_atTop.eventually hb).and (eventually_ge_atTop 9))
  refine ⟨2 ^ A * C₀ + 1, by positivity, N₁, fun N hN q hq b hb m hm ↦ ?_⟩
  obtain ⟨hlogN, hN9⟩ := hN₁ N hN
  have hN0 : (9 : ℝ) ≤ N := by exact_mod_cast hN9
  have hlog0 : 0 < Real.log N := Real.log_pos (by linarith)
  have hLA : 0 < Real.log N ^ A := Real.rpow_pos_of_pos hlog0 A
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hsqrt : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← Real.sqrt_eq_rpow] at hlogN
  -- `8 √N ≤ N / (log N)^A`
  have hsmall : 8 * Real.sqrt N ≤ N / Real.log N ^ A := by
    rw [le_div_iff₀ hLA]
    have hs0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    nlinarith
  have hbase : N / Real.log N ^ A ≤ (2 ^ A * C₀ + 1) * N / Real.log N ^ A := by
    rw [mul_div_assoc]
    have : 0 ≤ N / Real.log N ^ A := by positivity
    have h2 : 0 ≤ 2 ^ A * C₀ := by positivity
    nlinarith [mul_nonneg h2 this]
  by_cases hmN : (m : ℝ) ≤ Real.sqrt N
  · -- trivial bound
    have hm0 : (0 : ℝ) ≤ m := by positivity
    have h1 : psiMod m q b ≤ 7 * m := by
      refine (psiMod_le_psi _ _ _).trans ((Chebyshev.psi_le_const_mul_self hm0).trans ?_)
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      nlinarith
    have h2 : (m : ℝ) / q.totient ≤ m := div_le_self hm0 hφ
    have h3 : |psiMod m q b - m / q.totient| ≤ 8 * Real.sqrt N := by
      rw [abs_le]
      have := psiMod_nonneg (m : ℝ) q b
      have : 0 ≤ (m : ℝ) / q.totient := by positivity
      constructor <;> linarith
    linarith
  · push Not at hmN
    have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hm
    have hs3 : (3 : ℝ) ≤ Real.sqrt N := by
      rw [show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hN0
    have hm2 : (2 : ℝ) < m := by linarith
    have h := h₀ m hm2 q hq b hb
    have hlogm : Real.log N / 2 ≤ Real.log m := by
      have : Real.log (Real.sqrt N) = Real.log N / 2 := by
        rw [Real.log_sqrt (by linarith)]
      rw [← this]
      exact Real.log_le_log (by linarith) hmN.le
    have hlogm0 : 0 < Real.log N / 2 := by positivity
    have hpow : (Real.log N / 2) ^ A ≤ Real.log m ^ A :=
      Real.rpow_le_rpow hlogm0.le hlogm hA.le
    have hpow' : (Real.log N / 2) ^ A = Real.log N ^ A / 2 ^ A := by
      rw [Real.div_rpow hlog0.le (by norm_num)]
    have h2A : 0 < (2 : ℝ) ^ A := Real.rpow_pos_of_pos (by norm_num) A
    calc |psiMod m q b - m / q.totient| ≤ C₀ * m / Real.log m ^ A := h
      _ ≤ C₀ * N / (Real.log N ^ A / 2 ^ A) := by
          rw [← hpow']
          apply div_le_div₀ (by positivity) (by gcongr) (by positivity) hpow
      _ = 2 ^ A * C₀ * N / Real.log N ^ A := by field_simp
      _ ≤ (2 ^ A * C₀ + 1) * N / Real.log N ^ A := by
          gcongr
          linarith

/-- **Major arcs**, assuming the prime number theorem with an error term: for every `A > 0`,
`|S(N, a/q + β) − (μ(q)/φ(q)) T(N, β)| ≤ φ(q) (C N/(log N)^A)(1 + 2π|β|N) + q log N`. -/
theorem exists_norm_S_sub_major_le (hPNT : PNTStatement) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : ℕ, 1 ≤ q → ∀ a : ℤ, IsCoprime a q → ∀ β : ℝ,
      ‖S N (a / q + β) - (((μ q : ℤ) : ℂ) / q.totient) * T N β‖ ≤
        q.totient * (C * N / Real.log N ^ A * (1 + 2 * Real.pi * |β| * N)) +
          q * Real.log N := by
  obtain ⟨C, hC, N₀, h⟩ := exists_psiMod_uniform hPNT hA
  refine ⟨C, hC, N₀, fun N hN q hq a ha β ↦ ?_⟩
  exact norm_S_sub_major_le (by omega) ha N β (fun b hb m hm ↦
    h N hN q hq b (mem_filter.1 hb).2 m hm)

end ThreePrimes
