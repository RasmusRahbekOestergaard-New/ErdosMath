import Mathlib
import Definitions.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution {d : ℕ} (hd : 0 < d) (Q : ℕ) (g : ℕ → ℝ) :
    ∑ q ∈ Icc 1 Q with d ∣ q, g q = ∑ k ∈ Icc 1 (Q / d), g (d * k) := by
  refine sum_nbij' (fun q ↦ q / d) (fun k ↦ d * k) (fun q hq ↦ ?_) (fun k hk ↦ ?_)
    (fun q hq ↦ ?_) (fun k _ ↦ ?_) (fun q hq ↦ ?_)
  · simp only [mem_filter, mem_Icc] at hq ⊢
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hq.2) hd, Nat.div_le_div_right hq.1.2⟩
  · simp only [mem_filter, mem_Icc] at hk ⊢
    refine ⟨⟨Nat.mul_pos hd hk.1, ?_⟩, dvd_mul_right d k⟩
    calc d * k ≤ d * (Q / d) := Nat.mul_le_mul_left d hk.2
      _ ≤ Q := Nat.mul_div_le Q d
  · simp only [mem_filter, mem_Icc] at hq
    exact Nat.mul_div_cancel' hq.2
  · exact Nat.mul_div_cancel_left k hd
  · simp only [mem_filter, mem_Icc] at hq
    rw [Nat.mul_div_cancel' hq.2]
