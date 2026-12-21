import Mathlib
import Theorems.Thm_BoundedPrimeGap_bounded_prime_gap_246_v2
import Definitions.Def_E5_Defs
import Theorems.Thm_Erdos5_frequently_prime_gap_le_246

open Filter Real
open scoped Topology
open Erdos5
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n in atTop, normalizedGap n < ε := by
  have hlog : ∀ᶠ n : ℕ in atTop, 246 / ε < log (n : ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  refine (frequently_prime_gap_le_246.and_eventually hlog).mono fun n ⟨hn, hn'⟩ => ?_
  have hpos : 0 < log (n : ℝ) := lt_trans (by positivity) hn'
  have hgap : (primeGap n : ℝ) ≤ 246 := by exact_mod_cast hn
  rw [normalizedGap, div_lt_iff₀ hpos]
  rw [div_lt_iff₀ hε] at hn'
  linarith [mul_comm ε (log (n : ℝ))]
