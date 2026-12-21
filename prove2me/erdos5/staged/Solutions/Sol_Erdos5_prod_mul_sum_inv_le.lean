import Mathlib

open Finset
open Classical
theorem solution (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∀ V : ℕ, (∏ p ∈ s, (1 - 1 / (p : ℝ))) * ∑ b ∈ Icc 1 V, 1 / (b : ℝ) ≤
      ∑ b ∈ Icc 1 V with ∀ p ∈ s, ¬ p ∣ b, 1 / (b : ℝ) := by
  induction s using Finset.induction_on with
  | empty => intro V; simp
  | insert p s hps ih =>
    intro V
    have hp : p.Prime := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    set F : ℕ → Finset ℕ := fun V => {b ∈ Icc 1 V | ∀ q ∈ s, ¬ q ∣ b} with hF
    have hfilter : {b ∈ Icc 1 V | ∀ q ∈ insert p s, ¬ q ∣ b} = {b ∈ F V | ¬ p ∣ b} := by
      ext b; simp only [hF, mem_filter, forall_mem_insert]; tauto
    have himage : {b ∈ F V | p ∣ b} = (F (V / p)).image (p * ·) := by
      ext b
      simp only [hF, mem_filter, mem_image, mem_Icc]
      constructor
      · rintro ⟨⟨⟨hb1, hbV⟩, hbs⟩, c, rfl⟩
        refine ⟨c, ⟨⟨?_, ?_⟩, fun q hq hqc => hbs q hq (hqc.mul_left p)⟩, rfl⟩
        · exact Nat.pos_of_ne_zero (by rintro rfl; simp at hb1)
        · rw [Nat.le_div_iff_mul_le hp.pos, mul_comm]; exact hbV
      · rintro ⟨c, ⟨⟨hc1, hcV⟩, hcs⟩, rfl⟩
        rw [Nat.le_div_iff_mul_le hp.pos, mul_comm] at hcV
        refine ⟨⟨⟨Nat.mul_pos hp.pos hc1, hcV⟩, fun q hq hqpc => ?_⟩, dvd_mul_right _ _⟩
        rcases ((hs' q hq).dvd_mul).1 hqpc with h | h
        · exact hps (((Nat.prime_dvd_prime_iff_eq (hs' q hq) hp).1 h) ▸ hq)
        · exact hcs q hq h
    have hsplit : ∑ b ∈ F V with p ∣ b, 1 / (b : ℝ) + ∑ b ∈ F V with ¬ p ∣ b, 1 / (b : ℝ) =
        ∑ b ∈ F V, 1 / (b : ℝ) := sum_filter_add_sum_filter_not _ _ _
    have hdiv : ∑ b ∈ F V with p ∣ b, 1 / (b : ℝ) = 1 / p * ∑ c ∈ F (V / p), 1 / (c : ℝ) := by
      rw [himage, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h), mul_sum]
      refine sum_congr rfl fun c _ => ?_
      push_cast; rw [one_div_mul_one_div]
    have hmono : ∑ c ∈ F (V / p), 1 / (c : ℝ) ≤ ∑ c ∈ F V, 1 / (c : ℝ) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro c hc
      simp only [hF, mem_filter, mem_Icc] at hc ⊢
      exact ⟨⟨hc.1.1, hc.1.2.trans (Nat.div_le_self _ _)⟩, hc.2⟩
    have h1p : 0 ≤ 1 - 1 / (p : ℝ) := by
      rw [sub_nonneg, div_le_one hp0]; exact_mod_cast hp.pos
    have hpinv : 0 ≤ 1 / (p : ℝ) := by positivity
    have hih := ih hs' V
    rw [hfilter, prod_insert hps]
    calc ((1 - 1 / (p : ℝ)) * ∏ q ∈ s, (1 - 1 / (q : ℝ))) * ∑ b ∈ Icc 1 V, 1 / (b : ℝ)
        = (1 - 1 / (p : ℝ)) * ((∏ q ∈ s, (1 - 1 / (q : ℝ))) * ∑ b ∈ Icc 1 V, 1 / (b : ℝ)) := by
          ring
      _ ≤ (1 - 1 / (p : ℝ)) * ∑ b ∈ F V, 1 / (b : ℝ) := mul_le_mul_of_nonneg_left hih h1p
      _ ≤ ∑ b ∈ F V with ¬ p ∣ b, 1 / (b : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left hmono hpinv]
