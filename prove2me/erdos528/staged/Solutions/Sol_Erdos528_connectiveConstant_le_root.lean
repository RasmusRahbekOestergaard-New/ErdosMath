import Mathlib
import Definitions.Def_E528_Basic

section
open Finset Filter Topology

namespace Erdos528

variable {k : ℕ}

section Cut

variable {m n : ℕ}

end Cut

lemma u_nonneg (hk : 1 ≤ k) (n : ℕ) : 0 ≤ u k n :=
  Real.log_nonneg (by exact_mod_cast one_le_f n hk)

lemma bddBelow_u (hk : 1 ≤ k) : BddBelow (Set.range fun n : ℕ => u k n / n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (u_nonneg hk n) n.cast_nonneg⟩

lemma root_eq_exp (hk : 1 ≤ k) (n : ℕ) :
    (f n k : ℝ) ^ (1 / (n : ℝ)) = Real.exp (u k n / n) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast one_le_f n hk), u, mul_one_div]

lemma tendsto_exp_lim (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (Real.exp (u_subadditive hk).lim)) := by
  simp_rw [root_eq_exp hk]
  exact (Real.continuous_exp.tendsto _).comp ((u_subadditive hk).tendsto_lim (bddBelow_u hk))

lemma connectiveConstant_eq (hk : 1 ≤ k) :
    connectiveConstant k = Real.exp (u_subadditive hk).lim :=
  (tendsto_exp_lim hk).limUnder_eq

section Bridges

end Bridges

end Erdos528
end

open Finset Filter Topology
open Erdos528
variable {k : ℕ}
theorem solution (hk : 1 ≤ k) {n : ℕ} (hn : n ≠ 0) :
    connectiveConstant k ≤ (f n k : ℝ) ^ (1 / (n : ℝ)) := by
  rw [connectiveConstant_eq hk, root_eq_exp hk, Real.exp_le_exp]
  exact (u_subadditive hk).lim_le_div (bddBelow_u hk) hn
