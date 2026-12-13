/-
Reduction of the Siegel–Walfisz theorem to a bound for character sums over primes.
-/
import ElliottHalberstam.Reduction
import ElliottHalberstam.SiegelWalfisz
import ElliottHalberstam.Asymptotics
import ElliottHalberstam.Equivalence
import ElliottHalberstam.BombieriVinogradov

/-!
# Siegel–Walfisz from character sums

The Siegel–Walfisz theorem in the form used for Bombieri–Vinogradov (`SiegelWalfiszStatement`)
follows from the corresponding bound for the twisted sums `ψ(x, χ) = ∑_{n ≤ x} Λ(n) χ(n)`:

`SiegelWalfiszCharStatement`: for every `A > 0` there is `C` with `|ψ(x, χ)| ≤ C x / (log x)^A`
for all `x > 2`, all `q ≤ (log x)^A` and all non-principal characters `χ` mod `q`.

`siegelWalfisz_of_char : SiegelWalfiszCharStatement → SiegelWalfiszStatement`.

The moduli `q > (log x)^(2A + 2)` are handled by the trivial bound (`EPsi_le_trivial`), and no
prime number theorem is needed because the main term is `ψ(x)/φ(q)`, not `x/φ(q)`.
`SiegelWalfiszCharStatement` itself is **not** proved here; it is the analytic statement about
zeros of Dirichlet `L`-functions near `s = 1`.
-/

open Finset ArithmeticFunction

namespace ElliottHalberstam

/-- The Siegel–Walfisz theorem for character sums (a statement; proved in `SiegelWalfiszChar.lean` and `SiegelTheorem.lean`). -/
def SiegelWalfiszCharStatement : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ q : ℕ, 1 ≤ q →
    (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖psiChar x χ‖ ≤ C * x / Real.log x ^ A

/-- `L^κ ≤ C x / L^A` for `x > 2`, where `L = log x`. -/
theorem absorb_rpow {κ A : ℝ} (hκ : 0 ≤ κ) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → Real.log x ^ κ ≤ C * (x / Real.log x ^ A) := by
  obtain ⟨K, hK, hb⟩ := exists_polylog_le_rpow (B := κ + A) (δ := 1) (by positivity) one_pos
  refine ⟨K, hK, fun x hx ↦ ?_⟩
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have h1 := hb x (by linarith)
  rw [Real.rpow_one] at h1
  have h2 : Real.log x ^ (κ + A) ≤ (2 + Real.log x) ^ (κ + A) :=
    Real.rpow_le_rpow hL.le (by linarith) (by positivity)
  have hLA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL A
  rw [mul_div_assoc', le_div_iff₀ hLA, ← Real.rpow_add hL]
  exact h2.trans h1

/-- `1/φ(q) ≤ 3/√q`. -/
theorem inv_totient_le {q : ℕ} (hq : 1 ≤ q) : ((q.totient : ℝ))⁻¹ ≤ 3 / √(q : ℝ) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hs0 : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq0
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hl2 := two_thirds_le_log_two
  have h1 : (Nat.log 2 q : ℝ) * Real.log 2 ≤ Real.log q := by
    have hpow : (2 : ℝ) ^ Nat.log 2 q ≤ q := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : q ≠ 0)
    have := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at this
  have h2 : Real.log q ≤ 2 * √(q : ℝ) - 2 := by
    have h := Real.log_le_sub_one_of_pos hs0
    rw [Real.log_sqrt hq0.le] at h
    linarith
  have h3 : (Nat.log 2 q : ℝ) + 1 ≤ 3 * √(q : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 q)]
  have h4 : (q : ℝ) ≤ q.totient * ((Nat.log 2 q : ℝ) + 1) := by
    exact_mod_cast le_totient_mul q
  have h5 : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt hq0.le
  have h6 : √(q : ℝ) ≤ 3 * q.totient := by
    have : √(q : ℝ) * √(q : ℝ) ≤ (3 * q.totient) * √(q : ℝ) := by
      rw [h5]
      calc (q : ℝ) ≤ q.totient * ((Nat.log 2 q : ℝ) + 1) := h4
        _ ≤ q.totient * (3 * √(q : ℝ)) := mul_le_mul_of_nonneg_left h3 hφ.le
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hs0
  rw [inv_eq_one_div, div_le_div_iff₀ hφ hs0]
  linarith

/-- The trivial bound: `E_ψ(x; q) ≤ (x/q + 1) log x + 3 x log x / √q`. -/
theorem EPsi_le_trivial {x : ℝ} (hx : 2 < x) {q : ℕ} (hq : 1 ≤ q) :
    EPsi x q ≤ (x / q + 1) * Real.log x + 3 * x * Real.log x / √(q : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set N : ℕ := ⌊x⌋₊ with hN
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx.le)
  have hlogN : Real.log (N : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hNx
  have : NeZero q := ⟨by omega⟩
  have : Nonempty (ZMod q)ˣ := ⟨1⟩
  refine ciSup_le fun a ↦ ?_
  have hpsi0 : 0 ≤ psiMod x q a := sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
  have hψ0 : 0 ≤ Chebyshev.psi x / (q.totient : ℝ) :=
    div_nonneg (sum_nonneg fun _ _ ↦ vonMangoldt_nonneg) (Nat.cast_nonneg _)
  have h1 : psiMod x q a ≤ (x / q + 1) * Real.log x := by
    calc psiMod x q a ≤ ∑ _n ∈ Ioc (0 : ℕ) N with ((_n : ℕ) : ZMod q) = a, Real.log x := by
          refine sum_le_sum fun n hn ↦ vonMangoldt_le_log.trans ?_
          have hn' := mem_Ioc.1 (mem_filter.1 hn).1
          exact (Real.log_le_log (by exact_mod_cast hn'.1) (by exact_mod_cast hn'.2)).trans hlogN
      _ = (#{m ∈ Ioc 0 N | ((m : ℕ) : ZMod q) = (a : ZMod q)} : ℝ) * Real.log x := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) / q + 1) * Real.log x :=
          mul_le_mul_of_nonneg_right (card_class_le_real N _) hL.le
      _ ≤ (x / q + 1) * Real.log x := by gcongr
  have h2 : Chebyshev.psi x / (q.totient : ℝ) ≤ 3 * x * Real.log x / √(q : ℝ) := by
    have hψ : Chebyshev.psi x ≤ x * Real.log x := by
      calc Chebyshev.psi x = ∑ e ∈ Ioc 0 N, Λ e := rfl
        _ ≤ N * Real.log N := sum_vonMangoldt_le N
        _ ≤ x * Real.log x := mul_le_mul hNx hlogN (Real.log_natCast_nonneg N) hx0.le
    rw [div_eq_mul_inv]
    calc Chebyshev.psi x * ((q.totient : ℝ))⁻¹ ≤ (x * Real.log x) * (3 / √(q : ℝ)) :=
          mul_le_mul hψ (inv_totient_le hq) (by positivity) (by positivity)
      _ = _ := by ring
  rw [abs_le]
  constructor <;> linarith

open scoped Classical in
/-- **Siegel–Walfisz from character sums.** -/
theorem siegelWalfisz_of_char (h : SiegelWalfiszCharStatement) : SiegelWalfiszStatement := by
  intro A hA
  set A₁ : ℝ := 2 * A + 2 with hA₁
  obtain ⟨C, hC, hchar⟩ := h A₁ (by rw [hA₁]; linarith)
  obtain ⟨K1, hK1, hk1⟩ := absorb_rpow (κ := A₁ + 1) (A := A) (by rw [hA₁]; linarith) hA
  obtain ⟨K2, hK2, hk2⟩ := absorb_rpow (κ := 1) (A := A) zero_le_one hA
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c2 : ℝ := ((Real.log 2) ^ (A + 2))⁻¹ with hc2
  set c3 : ℝ := ((Real.log 2) ^ (A + 1))⁻¹ with hc3
  have hc20 : 0 < c2 := by rw [hc2]; positivity
  have hc30 : 0 < c3 := by rw [hc3]; positivity
  refine ⟨K1 + C * c2 + c3 + K2 + 3, by positivity, fun x hx q hq ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  set L : ℝ := Real.log x with hLdef
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hx.le
  have hL : 0 < L := lt_of_lt_of_le hl2 hL2
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL A
  set R : ℝ := x / L ^ A with hR
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  rw [mul_div_assoc]
  -- comparison of negative powers of `L`
  have hpow : ∀ κ : ℝ, 0 ≤ κ → x / L ^ (A + κ) ≤ ((Real.log 2) ^ κ)⁻¹ * R := by
    intro κ hκ
    have h1 : (Real.log 2) ^ κ ≤ L ^ κ := Real.rpow_le_rpow hl2.le hL2 hκ
    have h2 : 0 < (Real.log 2) ^ κ := Real.rpow_pos_of_pos hl2 κ
    have h3 : 0 < L ^ κ := Real.rpow_pos_of_pos hL κ
    rw [hR, Real.rpow_add hL, inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hx0.le hLA.le)]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rcases le_or_gt (q : ℝ) (L ^ A₁) with hsmall | hlarge
  · -- small moduli: the hypothesis on character sums
    have : NeZero q := ⟨by omega⟩
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
    have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 hq
    set W : ℝ := C * x / L ^ A₁ with hW
    have hW0 : 0 ≤ W := by rw [hW]; positivity
    set N : ℕ := ⌊x⌋₊ with hN
    have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
    have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx.le)
    have hlogN : Real.log (N : ℝ) ≤ L :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hNx
    have h1 := totient_mul_EPsi_le (q := q) x
    have h2 : ‖psiChar x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)‖ ≤ q * L :=
      (norm_psiChar_one_sub_le q x).trans ((sum_vonMangoldt_not_coprime_le (by omega) N).trans
        (mul_le_mul_of_nonneg_left hlogN hq0.le))
    have h3 : ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ‖ ≤
        (q.totient : ℝ) * W := by
      calc ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ‖
          ≤ ∑ _χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), W :=
            sum_le_sum fun χ hχ ↦ hchar x hx q hq hsmall χ (mem_erase.1 hχ).1
        _ = ((univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) * W := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (q.totient : ℝ) * W := by
            refine mul_le_mul_of_nonneg_right ?_ hW0
            have hcard := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
            rw [Nat.card_eq_fintype_card] at hcard
            have : (univ.erase (1 : DirichletCharacter ℂ q)).card ≤ q.totient := by
              rw [← hcard]; exact card_le_univ _
            exact_mod_cast this
    have h4 : EPsi x q ≤ q * L + W := by
      have h5 : (q.totient : ℝ) * EPsi x q ≤ (q.totient : ℝ) * (q * L + W) := by
        have : (q : ℝ) * L ≤ (q.totient : ℝ) * (q * L) :=
          le_mul_of_one_le_left (by positivity) hφ1
        linarith
      exact le_of_mul_le_mul_left h5 hφ
    have h6 : (q : ℝ) * L ≤ K1 * R := by
      have : (q : ℝ) * L ≤ L ^ (A₁ + 1) := by
        rw [Real.rpow_add hL, Real.rpow_one]
        exact mul_le_mul_of_nonneg_right hsmall hL.le
      exact this.trans (hk1 x hx)
    have h7 : W ≤ C * c2 * R := by
      have := hpow (A + 2) (by linarith)
      rw [hW, mul_div_assoc, show A₁ = A + (A + 2) by rw [hA₁]; ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left this hC.le
    have : 0 ≤ c3 * R + K2 * R + 3 * R := by positivity
    linarith
  · -- large moduli: the trivial bound
    have ht := EPsi_le_trivial hx hq
    have hs : L ^ (A + 1) ≤ √(q : ℝ) := by
      have : L ^ (A + 1) = √(L ^ A₁) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]; congr 1; rw [hA₁]; ring
      rw [this]
      exact Real.sqrt_le_sqrt hlarge.le
    have hLA1 : 0 < L ^ (A + 1) := Real.rpow_pos_of_pos hL _
    have hLA₁ : 0 < L ^ A₁ := Real.rpow_pos_of_pos hL _
    have t1 : x / q * L ≤ c3 * R := by
      have h1 : x / q * L ≤ x / L ^ A₁ * L := by
        refine mul_le_mul_of_nonneg_right ?_ hL.le
        exact div_le_div_of_nonneg_left hx0.le hLA₁ hlarge.le
      have h2 : x / L ^ A₁ * L = x / L ^ (A + (A + 1)) := by
        rw [show A₁ = (A + (A + 1)) + 1 by rw [hA₁]; ring, Real.rpow_add hL, Real.rpow_one]
        field_simp
      rw [h2] at h1
      exact h1.trans (hpow (A + 1) (by linarith))
    have t2 : L ≤ K2 * R := by
      have := hk2 x hx
      rwa [Real.rpow_one] at this
    have t3 : 3 * x * L / √(q : ℝ) ≤ 3 * R := by
      have h1 : 3 * x * L / √(q : ℝ) ≤ 3 * x * L / L ^ (A + 1) :=
        div_le_div_of_nonneg_left (by positivity) hLA1 hs
      have h2 : 3 * x * L / L ^ (A + 1) = 3 * R := by
        rw [hR, Real.rpow_add hL, Real.rpow_one]; field_simp
      rw [h2] at h1; exact h1
    have : 0 ≤ K1 * R + C * c2 * R := by positivity
    linarith

/-- Bombieri–Vinogradov (ψ form) from the Siegel–Walfisz bound for character sums. -/
theorem bombieriVinogradov_of_char (h : SiegelWalfiszCharStatement) :
    BombieriVinogradovStatementPsi :=
  bombieriVinogradov_of_siegelWalfisz (siegelWalfisz_of_char h)

/-- Bombieri–Vinogradov (π form) from the Siegel–Walfisz bound for character sums. -/
theorem bombieriVinogradovPi_of_char (h : SiegelWalfiszCharStatement) :
    BombieriVinogradovStatement :=
  bombieriVinogradovPi_of_siegelWalfisz (siegelWalfisz_of_char h)

end ElliottHalberstam
