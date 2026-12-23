/- Modified for the row-specific search. See SEARCH.md. -/
/- Revised for the localized price bound. See BREAK.md. -/
/- Modified 2026-12-21 for a tighter 248 ppm schedule. See UPDATE.md. -/
/- Modified 2026-12-20 by Jerry Jiaheng Chen (@CubeJerry) with Google Antigravity
   for a 248 ppm row bias and tangent-ray repricing. See PROOF.md. -/
/- Apache-2.0. The sharp 40-digit rounding for Luka Spinoti's two-sided bias
   improvement, generated with OpenAI Codex. See PROOF.md for the search. -/
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

namespace Boost.Joint.Rounding

/-- Exact exponent in FinalSchedule.cost_le, before the strict compiler step. -/
def rate : ℚ :=
  (1455191685248258722517925719290664458944159150818023275848936633325969979093089172193083792121528680633913538308709141503950560730483796950754763543078169024602531871645161670115309617737782138237140659265029273600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010 : ℚ) /
  799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999992

def upper : ℚ :=
  (5726955390640006145986048697141582583517 : ℚ) / 3148426670490754304737137110053917138137

theorem strict : rate < upper := by decide +kernel

theorem admissible :
    5726955390640006145986048697141582583517 < 10^40 ∧
    0 < 3148426670490754304737137110053917138137 ∧
    3148426670490754304737137110053917138137 < 10^40 ∧
    Nat.Coprime 5726955390640006145986048697141582583517 3148426670490754304737137110053917138137 := by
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
  exact minimal (a := 4834850159459832583934345329412018206417)
    (b := 2657986687786769265086805557257779235890)
    (c := 5726955390640006145986048697141582583517)
    (d := 3148426670490754304737137110053917138137)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hp hq h

end Boost.Joint.Rounding
