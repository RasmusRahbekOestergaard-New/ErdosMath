import Mathlib

/-!
# The final inequality chain of the numerical ledger

The certificates in `BoundedGapsResearch` (README §8h, §8i) end with a short chain of real
arithmetic that combines certified component bounds into the three ledger lines and the total.
This file checks that chain in Lean.

**What this file does not do.** None of the quantities below is defined in Lean. They are real
numbers constrained only by the hypotheses, which restate the outputs of the Python certificates
(`data/cert_pfu_k36_noyoung_reopt.txt`, `data/cert_mask_k36_noyoung_reopt.txt`,
`data/cert_q_k36_nu191.txt`). So these lemmas verify the last arithmetic steps, not the
certificates themselves, and not the analytic statements that give the ledger its meaning.
-/

namespace BoundedGaps162

/-- **Mask loss.** The loss bound of the manuscript's conclusion,
`2 √(k Y m S_F) + 2 √(k X' n S_U) + (13 + D_q) m + D_p n + (26 + D_1) j`,
with `k = 36`, `Y = .2866`, `X' = Y · 3189 / 3477`, `D_q = 5/4`, and the certified component
bounds, is below `.00047388`. -/
theorem mask_loss_le (m n j SF SU Dp D1 : ℝ)
    (hn0 : 0 ≤ n) (hj0 : 0 ≤ j) (hSF0 : 0 ≤ SF) (hSU0 : 0 ≤ SU)
    (hm : m ≤ 717581 / 10 ^ 11) (hn : n ≤ 735260 / 10 ^ 11) (hj : j ≤ 530807 / 10 ^ 11)
    (hSF : SF ≤ 1388022 / 10 ^ 11) (hSU : SU ≤ 45158 / 10 ^ 11)
    (hDp : Dp ≤ 20765035090 / 10 ^ 9) (hD1 : D1 ≤ 1056380429 / 10 ^ 9) :
    2 * Real.sqrt (36 * (2866 / 10000) * m * SF)
        + 2 * Real.sqrt (36 * ((2866 / 10000) * 3189 / 3477) * n * SU)
        + (13 + 5 / 4) * m + Dp * n + (26 + D1) * j ≤ 47388 / 10 ^ 8 := by
  have hmS : m * SF ≤ (717581 / 10 ^ 11) * (1388022 / 10 ^ 11) :=
    mul_le_mul hm hSF hSF0 (by positivity)
  have hnS : n * SU ≤ (735260 / 10 ^ 11) * (45158 / 10 ^ 11) :=
    mul_le_mul hn hSU hSU0 (by positivity)
  have h1 : Real.sqrt (36 * (2866 / 10000) * m * SF) ≤ 320571 / 10 ^ 10 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have : 36 * (2866 / 10000) * m * SF = 36 * (2866 / 10000) * (m * SF) := by ring
    rw [this]
    calc 36 * (2866 / 10000) * (m * SF)
        ≤ 36 * (2866 / 10000) * ((717581 / 10 ^ 11) * (1388022 / 10 ^ 11)) :=
          mul_le_mul_of_nonneg_left hmS (by norm_num)
      _ ≤ (320571 / 10 ^ 10 : ℝ) ^ 2 := by norm_num
  have h2 : Real.sqrt (36 * ((2866 / 10000) * 3189 / 3477) * n * SU) ≤ 56054 / 10 ^ 10 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have : 36 * ((2866 / 10000) * 3189 / 3477) * n * SU
        = 36 * ((2866 / 10000) * 3189 / 3477) * (n * SU) := by ring
    rw [this]
    calc 36 * ((2866 / 10000) * 3189 / 3477) * (n * SU)
        ≤ 36 * ((2866 / 10000) * 3189 / 3477) * ((735260 / 10 ^ 11) * (45158 / 10 ^ 11)) :=
          mul_le_mul_of_nonneg_left hnS (by norm_num)
      _ ≤ (56054 / 10 ^ 10 : ℝ) ^ 2 := by norm_num
  have h3 : Dp * n ≤ (20765035090 / 10 ^ 9) * (735260 / 10 ^ 11) :=
    mul_le_mul hDp hn hn0 (by positivity)
  have h4 : (26 + D1) * j ≤ (26 + 1056380429 / 10 ^ 9) * (530807 / 10 ^ 11) :=
    mul_le_mul (by linarith) hj hj0 (by positivity)
  norm_num at h1 h2 h3 h4 hm ⊢
  linarith

/-- **Prime side.** The finite value with its radius, less the quadrature error and the cost of
replacing the densities, is above `−.0038326003`. -/
theorem prime_side_ge (P Pfin E1 E4 : ℝ)
    (hfin : -383257693056 / 10 ^ 14 - 455 / 10 ^ 17 ≤ Pfin)
    (hE1 : E1 ≤ 233 / 10 ^ 10) (hE4 : E4 ≤ 87 / 10 ^ 14) (hP : Pfin - E1 - E4 ≤ P) :
    -38326003 / 10 ^ 10 ≤ P := by
  norm_num at hfin hE1 hE4 ⊢
  linarith

/-- **Multiplier gain.** `Q = 2 M(F,R) − (26/25) N(F,F) − (14/13) N(R,R)` with the finite
contractions and the six error bounds of the certificate (each rounded outwards) is above
`.0095258`. -/
theorem multiplier_gain_ge (Q M NFF NRR err : ℝ)
    (hM : 984384182972 / 10 ^ 14 - 1 / 10 ^ 14 ≤ M)
    (hNFF : NFF ≤ 692488646200 / 10 ^ 14 + 1 / 10 ^ 14)
    (hNRR : NRR ≤ 264271980359 / 10 ^ 14 + 1 / 10 ^ 14)
    (herr : err ≤ 90636 / 10 ^ 10 + 33352 / 10 ^ 11 + 25436 / 10 ^ 11 + 99995 / 10 ^ 9
        + 40253 / 10 ^ 10 + 32154 / 10 ^ 11)
    (hQ : 2 * M - 26 / 25 * NFF - 14 / 13 * NRR - err ≤ Q) :
    95258 / 10 ^ 7 ≤ Q := by
  norm_num at hM hNFF hNRR herr ⊢
  linarith

/-- **Total.** The three lines give a positive total, more than `.005587` of the norm. -/
theorem ledger_total (P Q loss normF : ℝ)
    (hP : -38326003 / 10 ^ 10 ≤ P) (hQ : 95258 / 10 ^ 7 ≤ Q) (hloss : loss ≤ 47388 / 10 ^ 8)
    (hF0 : 0 < normF) (hF : normF ≤ 9340228930 / 10 ^ 10) :
    0 < P + Q - loss ∧ 5587 / 10 ^ 6 * normF ≤ P + Q - loss := by
  constructor
  · norm_num at hP hQ hloss ⊢; linarith
  · norm_num at hP hQ hloss hF ⊢; nlinarith

end BoundedGaps162
