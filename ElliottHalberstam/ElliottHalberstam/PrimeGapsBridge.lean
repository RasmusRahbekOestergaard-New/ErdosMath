import ElliottHalberstam.SiegelTheorem

/-!
# Bombieri–Vinogradov in the form used by PrimeGapsLib

[AxiomMath/PrimeGapsLib](https://github.com/AxiomMath/PrimeGapsLib) (Apache 2.0) proves in Lean
that the Bombieri–Vinogradov theorem implies `liminf (p_{n+1} − p_n) ≤ 246` (Maynard's sieve with
the Polymath 8b refinements), and also the bound `600` of Maynard. There the Bombieri–Vinogradov
theorem is a hypothesis, `BombieriVinogradov`, which is never discharged.

This file copies that hypothesis verbatim from the Mathlib-only statement file of PrimeGapsLib
(`Challenge/Basic.lean`), under the namespace `PrimeGapsChallenge`, and proves it from our
unconditional `bombieriVinogradov` (`SiegelTheorem.lean`). The two statements differ only in
inessential ways: theirs quantifies over real `x ≥ 3`, ours over integers `x > 2`, and the range
of moduli `q ≤ x^θ` is matched by passing to a slightly larger level `θ' < 1/2`.

* `PrimeGapsChallenge.BombieriVinogradov`: the hypothesis of PrimeGapsLib, copied verbatim.
* `primeGapsBombieriVinogradov`: it holds.
-/

open Finset Real

namespace PrimeGapsChallenge

/-! Copied verbatim from `Challenge/Basic.lean` of AxiomMath/PrimeGapsLib
(Copyright (c) 2026 Axiom Math, Apache 2.0). -/

noncomputable def Real.primeCountingZMod (x : ℝ) (q : ℕ) (a : ZMod q) : ℕ :=
  {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ≤ x}.ncard

-- from PNT+
noncomputable def pi (x : ℝ) : ℝ :=
  ⌊x⌋₊.primeCounting

local notation "π(" x "; " q ", " a ")" => Real.primeCountingZMod x q a
local notation "π(" x ")" => pi x

open Nat in
-- Corresponds to (1.3) in James Maynard's paper *Small gaps between primes*.
def BombieriVinogradov : Prop := ∀ θ < (1 / 2 : ℝ), ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
    ∑ q ∈ Icc (1 : ℕ) ⌊x ^ θ⌋₊, ⨆ a : (ZMod q)ˣ, |(π(x; q, a) - π(x) / φ q : ℝ)| ≤ c * x / x.log ^ A

/-- For real `x ≥ 0`, the counting function of PrimeGapsLib is ours at `⌊x⌋`. -/
theorem primeCountingZMod_eq {x : ℝ} (hx : 0 ≤ x) (q : ℕ) (a : ZMod q) :
    Real.primeCountingZMod x q a = ElliottHalberstam.primeCountingMod ⌊x⌋₊ q a := by
  rw [Real.primeCountingZMod, ElliottHalberstam.primeCountingMod, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, coe_filter, Nat.mem_primesLE, Nat.le_floor_iff hx]
  tauto

/-- The summand of PrimeGapsLib is our `E(⌊x⌋; q)`. -/
theorem summand_eq {x : ℝ} (hx : 0 ≤ x) (q : ℕ) :
    (⨆ a : (ZMod q)ˣ, |((Real.primeCountingZMod x q a : ℝ) - pi x / (q.totient : ℝ))|) =
      ElliottHalberstam.E ⌊x⌋₊ q := by
  simp only [ElliottHalberstam.E, primeCountingZMod_eq hx, pi]

end PrimeGapsChallenge

namespace ElliottHalberstam

/-- The trivial bound `E(n; q) ≤ n + 1`. -/
theorem E_le_succ (n q : ℕ) : E n q ≤ n + 1 := by
  have hπ : (Nat.primeCounting n : ℝ) ≤ n + 1 := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have : #(Nat.primesLE n) ≤ #(range (n + 1)) := by
      refine card_le_card fun p hp ↦ ?_
      rw [Nat.mem_primesLE] at hp
      exact mem_range.2 (by omega)
    rw [card_range] at this
    exact_mod_cast this
  refine Real.iSup_le (fun a ↦ ?_) (by positivity)
  have h1 : (primeCountingMod n q a : ℝ) ≤ Nat.primeCounting n := by
    rw [← Nat.primesLE_card_eq_primeCounting, primeCountingMod]
    exact_mod_cast card_filter_le _ _
  have h0 : (0 : ℝ) ≤ primeCountingMod n q a := Nat.cast_nonneg _
  have hφ : (0 : ℝ) ≤ (Nat.primeCounting n : ℝ) / q.totient := by positivity
  have h2 : (Nat.primeCounting n : ℝ) / q.totient ≤ Nat.primeCounting n := by
    rcases Nat.eq_zero_or_pos q.totient with h | h
    · rw [h, Nat.cast_zero, div_zero]; positivity
    · exact div_le_self (by positivity) (by exact_mod_cast h)
  rw [abs_le]
  constructor <;> linarith

/-- **The Bombieri–Vinogradov hypothesis of PrimeGapsLib holds.** -/
theorem primeGapsBombieriVinogradov : PrimeGapsChallenge.BombieriVinogradov := by
  intro θ hθ A hA
  have hA0 : (0 : ℝ) < A := by linarith
  set θ₀ : ℝ := max θ (1 / 4) with hθ₀
  have hθ₀1 : θ₀ < 1 / 2 := max_lt hθ (by norm_num)
  have hθ₀0 : (0 : ℝ) ≤ θ₀ := le_trans (by norm_num) (le_max_right _ _)
  set θ' : ℝ := (θ₀ + 1 / 2) / 2 with hθ'
  set δ : ℝ := θ' - θ₀ with hδ
  have hδ0 : 0 < δ := by rw [hδ, hθ']; linarith
  obtain ⟨C, hC, hbv⟩ := bombieriVinogradov θ' (by rw [hθ']; linarith) A hA0
  set N₀ : ℝ := (2 : ℝ) ^ (1 / δ) with hN₀
  have hN₀0 : 0 < N₀ := by positivity
  set X₀ : ℝ := N₀ + 4 with hX₀
  have hX₀3 : 3 ≤ X₀ := by rw [hX₀]; linarith
  have hlogX₀ : 0 < Real.log X₀ := Real.log_pos (by linarith)
  refine ⟨C * 2 ^ A + 2 * X₀ * Real.log X₀ ^ A, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  set n : ℕ := ⌊x⌋₊ with hn
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x < n + 1 := Nat.lt_floor_add_one x
  have hn3 : 3 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  simp_rw [PrimeGapsChallenge.summand_eq hx0]
  have hsum0 : ∀ s : Finset ℕ, 0 ≤ ∑ q ∈ s, E n q := fun s ↦ sum_nonneg fun q _ ↦ E_nonneg n q
  have hpos : 0 ≤ C * 2 ^ A * x / Real.log x ^ A := by positivity
  have hpos' : 0 ≤ 2 * X₀ * Real.log X₀ ^ A * x / Real.log x ^ A := by positivity
  rw [add_mul, add_div]
  rcases le_or_gt x X₀ with hxX | hxX
  · -- small `x`: the trivial bound
    refine le_trans ?_ (le_add_of_nonneg_left hpos)
    have hcard : ((Icc 1 ⌊x ^ θ⌋₊).card : ℝ) ≤ x := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      refine (Nat.floor_le (by positivity)).trans ?_
      calc x ^ θ ≤ x ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := rpow_one x
    have hE : ∀ q ∈ Icc 1 ⌊x ^ θ⌋₊, E n q ≤ 2 * x := fun q _ ↦
      (E_le_succ n q).trans (by linarith)
    calc ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, E n q ≤ (Icc 1 ⌊x ^ θ⌋₊).card • (2 * x) := sum_le_card_nsmul _ _ _ hE
      _ = ((Icc 1 ⌊x ^ θ⌋₊).card : ℝ) * (2 * x) := nsmul_eq_mul _ _
      _ ≤ x * (2 * x) := by gcongr
      _ ≤ 2 * X₀ * Real.log X₀ ^ A * x / Real.log x ^ A := by
        rw [le_div_iff₀ (by positivity)]
        have hlog : Real.log x ^ A ≤ Real.log X₀ ^ A :=
          rpow_le_rpow hlogx.le (Real.log_le_log (by linarith) hxX) hA0.le
        have : x * Real.log x ^ A ≤ X₀ * Real.log X₀ ^ A :=
          mul_le_mul hxX hlog (by positivity) (by linarith)
        nlinarith
  · -- large `x`: Bombieri–Vinogradov at the level `θ'`
    refine le_trans ?_ (le_add_of_nonneg_right hpos')
    have hnN : N₀ ≤ n := by linarith
    have hnδ : 2 ≤ (n : ℝ) ^ δ := by
      calc (2 : ℝ) = N₀ ^ δ := by
            rw [hN₀, ← rpow_mul (by norm_num), one_div_mul_cancel hδ0.ne', rpow_one]
        _ ≤ (n : ℝ) ^ δ := rpow_le_rpow hN₀0.le hnN hδ0.le
    have hrange : ⌊x ^ θ⌋₊ ≤ ⌊(n : ℝ) ^ θ'⌋₊ := by
      refine Nat.floor_le_floor ?_
      have hn0 : (0 : ℝ) < n := by linarith
      calc x ^ θ ≤ x ^ θ₀ := rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)
        _ ≤ (2 * n : ℝ) ^ θ₀ := rpow_le_rpow hx0 (by linarith) hθ₀0
        _ = 2 ^ θ₀ * (n : ℝ) ^ θ₀ := mul_rpow (by norm_num) hn0.le
        _ ≤ 2 * (n : ℝ) ^ θ₀ := by
            gcongr
            calc (2 : ℝ) ^ θ₀ ≤ 2 ^ (1 : ℝ) :=
                  rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 2 := rpow_one 2
        _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ θ₀ := by gcongr
        _ = (n : ℝ) ^ θ' := by rw [← rpow_add hn0, hδ]; ring_nf
    have hmono : ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, E n q ≤ ∑ q ∈ Icc 1 ⌊(n : ℝ) ^ θ'⌋₊, E n q :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hrange)
        fun q _ _ ↦ E_nonneg n q
    refine hmono.trans ((hbv n (by omega)).trans ?_)
    -- `log n ≥ (log x) / 2`, since `n ≥ x / 2 ≥ √x` for `x ≥ 4`
    have hlogn : Real.log x / 2 ≤ Real.log n := by
      have hn0 : (0 : ℝ) < n := by linarith
      have hx2 : x ≤ (n : ℝ) ^ 2 := by nlinarith
      have := Real.log_le_log (by linarith) hx2
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have hlogn0 : 0 < Real.log x / 2 := by positivity
    have hpow : (Real.log x / 2) ^ A ≤ Real.log n ^ A := rpow_le_rpow hlogn0.le hlogn hA0.le
    rw [div_rpow hlogx.le (by norm_num)] at hpow
    have hlA : 0 < Real.log x ^ A := by positivity
    have h2A : 0 < (2 : ℝ) ^ A := by positivity
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hpow) hlA]
    calc C * n * Real.log x ^ A ≤ C * x * Real.log x ^ A := by gcongr
      _ = C * 2 ^ A * x * (Real.log x ^ A / 2 ^ A) := by field_simp
      _ ≤ C * 2 ^ A * x * Real.log n ^ A := by gcongr

end ElliottHalberstam
