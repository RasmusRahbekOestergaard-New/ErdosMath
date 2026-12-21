import Mathlib

open Finset
open Classical
theorem solution (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    ∀ t : ℕ, ∑ d ∈ Icc 1 t, ∏ p ∈ s with p ∣ d, (1 + w p) ≤
      t * ∏ p ∈ s, (1 + w p / p) := by
  induction s using Finset.induction_on with
  | empty => intro t; simp
  | insert p s hps ih =>
    intro t
    have hp : p.Prime := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    set G : ℕ → ℝ := fun d => ∏ q ∈ s with q ∣ d, (1 + w q) with hG
    have hGnn : ∀ d, 0 ≤ G d := fun d => prod_nonneg fun q _ => by linarith [hw q]
    have hterm : ∀ d, ∏ q ∈ insert p s with q ∣ d, (1 + w q) =
        G d + if p ∣ d then w p * G d else 0 := by
      intro d
      rw [filter_insert]
      split_ifs with h
      · rw [prod_insert (fun h' => hps (mem_filter.1 h').1)]; ring
      · rw [add_zero]
    have hGmul : ∀ c, G (p * c) = G c := by
      intro c
      simp only [hG]
      refine prod_congr (filter_congr fun q hq => ?_) fun _ _ => rfl
      refine ⟨fun h => ?_, fun h => h.mul_left p⟩
      rcases ((hs' q hq).dvd_mul).1 h with h | h
      · exact absurd (((Nat.prime_dvd_prime_iff_eq (hs' q hq) hp).1 h) ▸ hq) hps
      · exact h
    have himage : {d ∈ Icc 1 t | p ∣ d} = (Icc 1 (t / p)).image (p * ·) := by
      ext d
      simp only [mem_filter, mem_image, mem_Icc]
      constructor
      · rintro ⟨⟨hd1, hdt⟩, c, rfl⟩
        refine ⟨c, ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hd1), ?_⟩, rfl⟩
        rw [Nat.le_div_iff_mul_le hp.pos, mul_comm]; exact hdt
      · rintro ⟨c, ⟨hc1, hct⟩, rfl⟩
        rw [Nat.le_div_iff_mul_le hp.pos, mul_comm] at hct
        exact ⟨⟨Nat.mul_pos hp.pos hc1, hct⟩, dvd_mul_right _ _⟩
    have hsecond : ∑ d ∈ Icc 1 t, (if p ∣ d then w p * G d else 0) =
        w p * ∑ c ∈ Icc 1 (t / p), G c := by
      rw [← sum_filter, himage, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
        mul_sum]
      exact sum_congr rfl fun c _ => by rw [hGmul]
    have h1 := ih hs' t
    have h2 := ih hs' (t / p)
    have hPi : 0 ≤ ∏ q ∈ s, (1 + w q / q) :=
      prod_nonneg fun q _ => by have := hw q; positivity
    have hdiv : ((t / p : ℕ) : ℝ) ≤ t / p := Nat.cast_div_le
    simp_rw [hterm, sum_add_distrib, hsecond, prod_insert hps]
    calc ∑ d ∈ Icc 1 t, G d + w p * ∑ c ∈ Icc 1 (t / p), G c
        ≤ t * ∏ q ∈ s, (1 + w q / q) + w p * ((t / p : ℝ) * ∏ q ∈ s, (1 + w q / q)) := by
          refine add_le_add h1 (mul_le_mul_of_nonneg_left (h2.trans ?_) (hw p))
          exact mul_le_mul_of_nonneg_right hdiv hPi
      _ = t * ((1 + w p / p) * ∏ q ∈ s, (1 + w q / q)) := by ring
