/-
The estimate of the type II sums in Vaughan's identity.
-/
import ElliottHalberstam.DyadicBlock
import ElliottHalberstam.TypeII

/-!
# The type II estimate

Summing the dyadic blocks `M = 2^j U` of the bilinear large sieve gives the estimate for the
type II term of Vaughan's identity, averaged over primitive characters (`typeII_le`).
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

/-- The elementary inequality behind the size of one dyadic block. -/
theorem block_const_le {m n x q u v : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m * n ≤ x)
    (hmv : m * v ≤ x) (hnu : n * u ≤ x) (hu : 0 < u) (hv : 0 < v) (hq : 0 ≤ q) :
    √(8 * m + 5 * q ^ 2 + 8) * √(4 * n + 5 * q ^ 2 + 8) * (√m * √n) ≤
      14 * x + 9 * q * x / √v + 8 * q * x / √u + 5 * q ^ 2 * √x := by
  have hx : 0 < x := lt_of_lt_of_le (by nlinarith) hmn
  set s := √x with hs
  set a := √v with ha
  set b := √u with hb
  have hs0 : 0 < s := Real.sqrt_pos.2 hx
  have ha0 : 0 < a := Real.sqrt_pos.2 hv
  have hb0 : 0 < b := Real.sqrt_pos.2 hu
  have hs2 : s ^ 2 = x := Real.sq_sqrt hx.le
  have ha2 : a ^ 2 = v := Real.sq_sqrt hv.le
  have hb2 : b ^ 2 = u := Real.sq_sqrt hu.le
  set S := 14 * s + 9 * q * s / a + 8 * q * s / b + 5 * q ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  -- `m ≤ x / v` and `n ≤ x / u`
  have hmle : m ≤ (s / a) ^ 2 := by
    rw [div_pow, hs2, ha2, le_div_iff₀ hv]; exact hmv
  have hnle : n ≤ (s / b) ^ 2 := by
    rw [div_pow, hs2, hb2, le_div_iff₀ hu]; exact hnu
  have hAB : (8 * m + 5 * q ^ 2 + 8) * (4 * n + 5 * q ^ 2 + 8) ≤ S ^ 2 := by
    have h1 : (8 * m + 5 * q ^ 2 + 8) * (4 * n + 5 * q ^ 2 + 8) ≤
        (16 * m + 5 * q ^ 2) * (12 * n + 5 * q ^ 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 : (16 * m + 5 * q ^ 2) * (12 * n + 5 * q ^ 2) ≤
        192 * s ^ 2 + 80 * q ^ 2 * (s / a) ^ 2 + 60 * q ^ 2 * (s / b) ^ 2 + 25 * q ^ 4 := by
      have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
      nlinarith [mul_le_mul_of_nonneg_left hmle hq2, mul_le_mul_of_nonneg_left hnle hq2]
    have h3 : 192 * s ^ 2 + 80 * q ^ 2 * (s / a) ^ 2 + 60 * q ^ 2 * (s / b) ^ 2 + 25 * q ^ 4 ≤
        S ^ 2 := by
      have e1 : 9 * q * s / a = 9 * q * (s / a) := by ring
      have e2 : 8 * q * s / b = 8 * q * (s / b) := by ring
      rw [hS, e1, e2]
      have p1 : 0 ≤ s / a := by positivity
      have p2 : 0 ≤ s / b := by positivity
      nlinarith [mul_nonneg hs0.le (mul_nonneg hq p1), mul_nonneg hs0.le (mul_nonneg hq p2),
        mul_nonneg hs0.le (sq_nonneg q), mul_nonneg (mul_nonneg hq p1) (mul_nonneg hq p2),
        mul_nonneg (mul_nonneg hq p1) (sq_nonneg q), mul_nonneg (mul_nonneg hq p2) (sq_nonneg q),
        sq_nonneg s, sq_nonneg (q * (s / a)), sq_nonneg (q * (s / b))]
    exact h1.trans (h2.trans h3)
  have hsqrtAB : √(8 * m + 5 * q ^ 2 + 8) * √(4 * n + 5 * q ^ 2 + 8) ≤ S := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_iff.2 ⟨hS0, hAB⟩
  have hsqrtmn : √m * √n ≤ s := by
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt hmn
  calc √(8 * m + 5 * q ^ 2 + 8) * √(4 * n + 5 * q ^ 2 + 8) * (√m * √n)
      ≤ S * s := mul_le_mul hsqrtAB hsqrtmn (by positivity) hS0
    _ = 14 * x + 9 * q * x / a + 8 * q * x / b + 5 * q ^ 2 * s := by
        rw [hS, ← hs2]; ring

/-- Dyadic blocks `(2^j U, 2^(j+1) U]`, `j < J`, tile `(U, 2^J U]`. -/
theorem sum_dyadic {R : Type*} [AddCommMonoid R] (f : ℕ → R) (U J : ℕ) :
    ∑ j ∈ range J, ∑ d ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), f d =
      ∑ d ∈ Ioc U (2 ^ J * U), f d := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih, show 2 ^ (J + 1) * U = 2 * (2 ^ J * U) by ring]
    exact sum_Ioc_consecutive f (Nat.le_mul_of_pos_left U (by positivity)) (by omega)

/-- The size of one dyadic block of the type II sum, uniformly in the block. -/
noncomputable def typeIIBlockBound (Q U V N : ℕ) : ℝ :=
  (2 + Real.log ((N : ℝ) + 1)) * (Real.log N *
    (14 * N + 9 * Q * N / √(V : ℝ) + 8 * Q * N / √(U : ℝ) + 5 * (Q : ℝ) ^ 2 * √(N : ℝ)))

theorem typeIIBlockBound_nonneg (Q U V N : ℕ) : 0 ≤ typeIIBlockBound Q U V N := by
  have h1 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have h2 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  unfold typeIIBlockBound
  positivity

open scoped Classical in
/-- One dyadic block of the type II sum. -/
theorem typeII_block_le {Q : ℕ} (hQ : 1 ≤ Q) {U V M : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hM : U ≤ M) (N : ℕ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ d ∈ Ioc M (2 * M), (high (μ : ArithmeticFunction ℝ) U d : ℂ) * χ (d : ZMod q) *
            ∑ k ∈ Ioc 0 (N / d), ((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ) *
              χ (k : ZMod q)‖ ≤ typeIIBlockBound Q U V N := by
  have hM1 : 1 ≤ M := hU.trans hM
  have h := bilinear_largeSieve_block hQ hM1 N
    (fun d ↦ (high (μ : ArithmeticFunction ℝ) U d : ℂ))
    (fun k ↦ ((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ))
  refine h.trans ?_
  set n' : ℕ := N / M with hn'
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  rcases lt_or_ge n' V with hlt | hge
  · -- all the coefficients `c(k)`, `k ≤ N / M < V`, vanish
    have hz : ∑ k ∈ Ioc 0 n', ‖((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ)‖ ^ 2 = 0 :=
      sum_eq_zero fun k hk ↦ by
        rw [high_vonMangoldt_mul_zeta_eq_zero (by have := (mem_Ioc.1 hk).2; omega)]
        simp
    rw [hz, Real.sqrt_zero, mul_zero, mul_zero, mul_zero]
    exact typeIIBlockBound_nonneg Q U V N
  · have hn1 : 1 ≤ n' := hV.trans hge
    have hMn : M * n' ≤ N := Nat.mul_div_le N M
    have hNpos : 0 < N := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hMn
    -- the two sums of squares
    have hsA : ∑ d ∈ Ioc M (2 * M), ‖(high (μ : ArithmeticFunction ℝ) U d : ℂ)‖ ^ 2 ≤ M := by
      calc ∑ d ∈ Ioc M (2 * M), ‖(high (μ : ArithmeticFunction ℝ) U d : ℂ)‖ ^ 2
          ≤ ∑ _d ∈ Ioc M (2 * M), (1 : ℝ) := by
            refine sum_le_sum fun d _ ↦ ?_
            rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, high_apply]
            split_ifs
            · norm_num
            · have h1 : |((μ d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
              have h2 : ((μ : ArithmeticFunction ℝ) d) ^ 2 = |((μ d : ℤ) : ℝ)| ^ 2 := by
                rw [sq_abs]; simp
              rw [h2]
              exact pow_le_one₀ (abs_nonneg _) h1
        _ = M := by
            rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
            congr 1; omega
    have hsB : ∑ k ∈ Ioc 0 n', ‖((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ)‖ ^ 2 ≤
        n' * Real.log N ^ 2 := by
      calc ∑ k ∈ Ioc 0 n', ‖((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ)‖ ^ 2
          ≤ ∑ _k ∈ Ioc 0 n', Real.log N ^ 2 := by
            refine sum_le_sum fun k hk ↦ ?_
            have hk' := mem_Ioc.1 hk
            rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
            refine pow_le_pow_left₀ (high_vonMangoldt_mul_zeta_nonneg V k) ?_ 2
            refine (high_vonMangoldt_mul_zeta_le V k).trans ?_
            refine Real.log_le_log (by exact_mod_cast hk'.1) ?_
            have : k ≤ N := hk'.2.trans (Nat.div_le_self N M)
            exact_mod_cast this
        _ = n' * Real.log N ^ 2 := by
            rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]
    have hrA : √(∑ d ∈ Ioc M (2 * M), ‖(high (μ : ArithmeticFunction ℝ) U d : ℂ)‖ ^ 2) ≤
        √(M : ℝ) := Real.sqrt_le_sqrt hsA
    have hrB : √(∑ k ∈ Ioc 0 n', ‖((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ)‖ ^ 2) ≤
        √(n' : ℝ) * Real.log N := by
      refine (Real.sqrt_le_sqrt hsB).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (Nat.cast_nonneg n'), Real.sqrt_sq hL0]
    -- the constants
    have hc1 : 4 * ((2 * M + 1 : ℕ) : ℝ) + 5 * (Q : ℝ) ^ 2 + 4 = 8 * (M : ℝ) + 5 * (Q : ℝ) ^ 2 + 8 := by
      push_cast; ring
    have hc2 : 4 * ((n' + 1 : ℕ) : ℝ) + 5 * (Q : ℝ) ^ 2 + 4 = 4 * (n' : ℝ) + 5 * (Q : ℝ) ^ 2 + 8 := by
      push_cast; ring
    have hlog : Real.log ((n' + 1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) + 1) := by
      refine Real.log_le_log (by positivity) ?_
      have : n' ≤ N := Nat.div_le_self N M
      push_cast
      exact_mod_cast Nat.succ_le_succ this
    have hblock := block_const_le (m := (M : ℝ)) (n := (n' : ℝ)) (x := (N : ℝ)) (q := (Q : ℝ))
      (u := (U : ℝ)) (v := (V : ℝ)) (by exact_mod_cast hM1) (by exact_mod_cast hn1)
      (by exact_mod_cast hMn)
      (by exact_mod_cast (Nat.mul_le_mul_left M hge).trans hMn)
      (by exact_mod_cast (show n' * U ≤ N from
        (Nat.mul_le_mul_left n' hM).trans (by rw [mul_comm]; exact hMn)))
      (by exact_mod_cast hU) (by exact_mod_cast hV) (Nat.cast_nonneg Q)
    rw [hc1, hc2]
    unfold typeIIBlockBound
    have hlog0 : 0 ≤ Real.log ((n' + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have hlogN : 0 ≤ Real.log ((N : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
    calc √(8 * (M : ℝ) + 5 * (Q : ℝ) ^ 2 + 8) * √(4 * (n' : ℝ) + 5 * (Q : ℝ) ^ 2 + 8) *
          (√(∑ d ∈ Ioc M (2 * M), ‖(high (μ : ArithmeticFunction ℝ) U d : ℂ)‖ ^ 2) *
            √(∑ k ∈ Ioc 0 n', ‖((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ)‖ ^ 2))
        ≤ √(8 * (M : ℝ) + 5 * (Q : ℝ) ^ 2 + 8) * √(4 * (n' : ℝ) + 5 * (Q : ℝ) ^ 2 + 8) *
          (√(M : ℝ) * (√(n' : ℝ) * Real.log N)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hrA hrB (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)) (by positivity)
      _ = Real.log N * (√(8 * (M : ℝ) + 5 * (Q : ℝ) ^ 2 + 8) *
            √(4 * (n' : ℝ) + 5 * (Q : ℝ) ^ 2 + 8) * (√(M : ℝ) * √(n' : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hblock hL0

open scoped Classical in
/-- **The type II estimate.**  For `U, V ≥ 1`, the type II term `μ_{>U} * Λ_{>V} * ζ` of
Vaughan's identity satisfies
`∑_{q ≤ Q} (q/φ(q)) ∑*_χ |∑_{n ≤ N} (μ_{>U} * Λ_{>V} * ζ)(n) χ(n)|`
`  ≤ (log₂ N + 1) (2 + log(N + 1)) log N · (14N + 9QN/√V + 8QN/√U + 5Q²√N)`. -/
theorem typeII_le {Q : ℕ} (hQ : 1 ≤ Q) {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (N : ℕ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
            (ζ : ArithmeticFunction ℝ)) n : ℂ) * χ (n : ZMod q)‖ ≤
      (Nat.log 2 N + 1 : ℕ) * typeIIBlockBound Q U V N := by
  set J : ℕ := Nat.log 2 N + 1 with hJ
  have hNJ : N ≤ 2 ^ J * U :=
    (Nat.lt_pow_succ_log_self (by norm_num) N).le.trans (Nat.le_mul_of_pos_right _ (by omega))
  set g : ∀ q : ℕ, DirichletCharacter ℂ q → ℕ → ℂ := fun q χ d ↦
    (high (μ : ArithmeticFunction ℝ) U d : ℂ) * χ (d : ZMod q) *
      ∑ k ∈ Ioc 0 (N / d), ((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ) * χ (k : ZMod q)
    with hg
  have hg0 : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (d : ℕ), d ≤ U → g q χ d = 0 := by
    intro q χ d hd
    simp [hg, hd]
  have hgN : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (d : ℕ), N < d → g q χ d = 0 := by
    intro q χ d hd
    simp [hg, Nat.div_eq_of_lt hd]
  -- the type II sum is the sum of its dyadic blocks
  have hsplit : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      ∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
        (ζ : ArithmeticFunction ℝ)) n : ℂ) * χ (n : ZMod q) =
        ∑ j ∈ range J, ∑ d ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), g q χ d := by
    intro q χ
    rw [sum_typeII_eq, sum_dyadic]
    have h1 : ∑ d ∈ Ioc 0 N, g q χ d = ∑ d ∈ Ioc 0 (2 ^ J * U), g q χ d :=
      sum_subset (Ioc_subset_Ioc le_rfl hNJ) fun d hd hnd ↦ hgN q χ d (by
        simp only [mem_Ioc] at hd hnd; omega)
    have h2 : ∑ d ∈ Ioc U (2 ^ J * U), g q χ d = ∑ d ∈ Ioc 0 (2 ^ J * U), g q χ d :=
      sum_subset (Ioc_subset_Ioc (Nat.zero_le U) le_rfl) fun d hd hnd ↦ hg0 q χ d (by
        simp only [mem_Ioc] at hd hnd; omega)
    rw [h2, ← h1]
  simp_rw [hsplit]
  calc ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ j ∈ range J, ∑ d ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), g q χ d‖
      ≤ ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
          ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
            ∑ j ∈ range J, (1 : ℝ) * ‖∑ d ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), g q χ d‖ := by
        refine sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
          (sum_le_sum fun χ _ ↦ ?_) (by positivity)
        simp only [one_mul]
        exact norm_sum_le _ _
    _ = ∑ j ∈ range J, (1 : ℝ) * ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
          ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
            ‖∑ d ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), g q χ d‖ :=
        sum_weighted_comm (Icc 1 Q) (range J) (fun q ↦ (q : ℝ) / q.totient) (fun _ ↦ 1)
          (fun q ↦ (univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive))
          (fun j q χ ↦ ‖∑ d ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), g q χ d‖)
    _ ≤ ∑ _j ∈ range J, typeIIBlockBound Q U V N := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [one_mul]
        exact typeII_block_le hQ hU hV (Nat.le_mul_of_pos_left U (by positivity)) N
    _ = (J : ℕ) * typeIIBlockBound Q U V N := by
        rw [sum_const, card_range, nsmul_eq_mul]

end ElliottHalberstam
