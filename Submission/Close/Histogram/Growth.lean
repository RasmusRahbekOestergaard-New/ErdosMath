import Submission.Close.Histogram.Log
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic

/-! Polynomial overhead is paid after fixing the odd prime. In
particular the strict gap for the rows depends on that prime. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Expand
open Filter Finset Face.LogBounds

theorem eventual_log {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, bits n ≤ ε * (n : ℝ) := by
  have h := Real.isLittleO_log_id_atTop.def (mul_pos he Log.denom)
  have t := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  filter_upwards [t] with n hn
  change ‖Real.log (n : ℝ)‖ ≤ ε * Real.log 2 * ‖(n : ℝ)‖ at hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hn
  rw [bits,div_le_iff₀ Log.denom,mul_right_comm]
  exact (le_abs_self _).trans hn

theorem eventual_const (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c ≤ ε*(n : ℝ) := by
  have t := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (c/ε))
  filter_upwards [t] with n hn
  rw [mul_comm]
  exact (div_le_iff₀ he).mp hn

theorem polynomial (C d : ℕ) {B : ℝ} (hb : 0 < B) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, bits ((((C*a+1)^d : ℕ) : ℝ)*B) ≤ ε*(a : ℝ) := by
  have hd : 0 < (d:ℝ) + 1 := by positivity
  have g := eventual_log (div_pos (half_pos he) hd)
  have b := eventual_const ((d:ℝ)*bits ((C:ℝ)+1) + bits B) (half_pos he)
  filter_upwards [g,b,eventually_ge_atTop 1] with a ha h h1
  have hp : (0:ℝ) < a := Nat.cast_pos.mpr h1
  have u : (0:ℝ) < C*(a:ℝ)+1 := by positivity
  have v : bits ((C:ℝ)*a+1) ≤ bits ((C:ℝ)+1) + bits (a:ℝ) := by
    rw [← Log.mul (by positivity) hp]
    apply (Log.le_iff u (by positivity)).mpr
    rw [add_mul,one_mul]
    exact add_le_add le_rfl (by exact_mod_cast h1)
  have r : (d:ℝ) * bits a ≤ (ε/2)*(a:ℝ) := by
    apply (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg d)).trans
    apply le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (show 0 ≤ ε/2 / ((d:ℝ)+1) * a by positivity))
    rw [← mul_assoc,mul_div_cancel₀ _ hd.ne']
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Log.mul (pow_pos u _) hb,Log.power]
  linarith only [r,h,mul_le_mul_of_nonneg_left v (Nat.cast_nonneg d)]

theorem ceil_gap {p : ℕ} [Fact p.Prime] (hp : 2 < p) : bits p < Nat.clog 2 p := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) p
  have ne : p ≠ 2^Nat.clog 2 p := by
    intro e
    have pr : Nat.Prime (2^Nat.clog 2 p) := by
      have k := (Fact.out : p.Prime)
      rw [e] at k
      exact k
    have u : Nat.clog 2 p = 1 := by
      by_contra hne
      exact Nat.Prime.not_prime_pow' hne pr
    rw [u,pow_one] at e
    exact (ne_of_lt hp) e.symm
  apply lt_of_lt_of_eq _ (Log.two (Nat.clog 2 p))
  exact (Log.lt_iff (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) (by positivity)).mpr
    (by exact_mod_cast lt_of_le_of_ne h ne)

end Close.Expand
