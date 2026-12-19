/- Apache-2.0. The sharp 40-digit rounding for Luka Spinoti's two-sided bias
   improvement, generated with OpenAI Codex. See PROOF.md for the search. -/
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

namespace Boost.Joint.Rounding

/-- Exact exponent in FinalSchedule.cost_le, before the strict compiler step. -/
def rate : ℚ :=
  (1455191691140938888733986941515984720113839456415746486720621703591557545021258021449781935036667825516199476764221397866013808857674761279586565319052525319463855038673713710337767992561806908661969481223703721745756675270526529342506513618733774951690264481835902611512706968604117162948164229689559672470634496000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010 : ℚ) /
  799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999992

def upper : ℚ :=
  (986309958007636821540212360570578176215 : ℚ) / 542229570997246866534720640876570865493

theorem strict : rate < upper := by decide +kernel

theorem admissible :
    986309958007636821540212360570578176215 < 10^40 ∧
    0 < 542229570997246866534720640876570865493 ∧
    542229570997246866534720640876570865493 < 10^40 ∧
    Nat.Coprime 986309958007636821540212360570578176215 542229570997246866534720640876570865493 := by
  decide +kernel

/-- A fraction strictly between two Farey neighbors needs at least the sum
of their numerators. No coprimality assumption on p and q is needed. -/
private theorem gap {a b c d p q : ℕ} (adj : c*b = a*d+1)
    (left : a*q < p*b) (right : p*d < c*q) : a+c ≤ p := by
  have h₁ := Nat.mul_le_mul_left c (Nat.succ_le_of_lt left)
  have h₂ := Nat.mul_le_mul_left a (Nat.succ_le_of_lt right)
  rw [Nat.mul_succ] at h₁ h₂
  have eq : c*(p*b) + a*(c*q) = c*(a*q) + a*(p*d) + p := by
    calc
      _ = (c*b)*p + a*(c*q) := by ring
      _ = _ := by rw [adj]; ring
  omega

private theorem cross {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : (a : ℚ) / b < (c : ℚ) / d) : a*d < c*b := by
  have t := (div_lt_div_iff₀ (by exact_mod_cast hb : (0 : ℚ) < b)
    (by exact_mod_cast hd : (0 : ℚ) < d)).mp h
  exact_mod_cast t

private theorem minimal {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (adj : c*b = a*d+1) (tooBig : 10^40 ≤ a+c) (below : (a : ℚ) / b < rate)
    {p q : ℕ} (hp : p < 10^40) (hq : 0 < q) (h : rate < (p : ℚ) / q) :
    (c : ℚ) / d ≤ (p : ℚ) / q := by
  apply le_of_not_gt
  intro right
  exact (not_le_of_gt hp) (tooBig.trans
    (gap adj (cross hb hq (below.trans h)) (cross hq hd right)))

/-- Even allowing denominators of arbitrary size, no smaller rational
above this rate has a numerator of at most 40 decimal digits. -/
theorem optimal {p q : ℕ} (hp : p < 10^40) (hq : 0 < q) (h : rate < (p : ℚ) / q) :
    upper ≤ (p : ℚ) / q := by
  exact minimal (a := 9763226202106067911082170494587563771313)
    (b := 5367389746130965492603160990072794635434)
    (c := 986309958007636821540212360570578176215)
    (d := 542229570997246866534720640876570865493)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hp hq h

end Boost.Joint.Rounding
