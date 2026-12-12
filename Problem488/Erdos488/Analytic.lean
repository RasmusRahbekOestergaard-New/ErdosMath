import Erdos488.Counting

/-!
# Step 4: some `T` satisfies the key inequality

We show that there are `T ≥ 1` and `Z` with

    2·|A_T| ≤ W·(67T - 1)·Σ_{u smooth, T < u ≤ Z} 1/u.

The note averages over real `τ` with `dτ/τ` and uses `Ψ(67x)/Ψ(x) → 1`. Here instead:

* average over integers `T ∈ [X, Y)` with weight `1/T`, where `X = 66000`;
* bound the harmonic block `Σ_{u/67 < T < u} 1/T ≤ log 68 < 4.25` by telescoping
  `1/T ≤ log T - log (T-1)`;
* take `Y = 67^j` with `Ψ(67Y) ≤ 1.01·Ψ(Y)`, which exists for arbitrarily large `j`
  (`exists_ratio_small`).

The numerical heart is `67·W·0.99 > 2·4.25·1.01`, i.e. `8.72 > 8.585`.
-/

open Finset Real

open scoped Classical

namespace Erdos488

/-- `F T Z = Σ_{u smooth, T < u ≤ Z} 1/u`. -/
noncomputable def F (T Z : ℕ) : ℝ := ∑ u ∈ Ioc T Z with u ∈ S, (1 / (u : ℝ))

/-- Telescoping: `Σ_{a ≤ T < b} 1/T ≤ log (b - 1) - log (a - 1)` for `2 ≤ a ≤ b`. -/
lemma sum_inv_Ico_le_log {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ T ∈ Ico a b, (1 / (T : ℝ)) ≤ log ((b : ℝ) - 1) - log ((a : ℝ) - 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab]
    have hb : (2 : ℝ) ≤ b := by exact_mod_cast ha.trans hab
    have hstep : 1 / (b : ℝ) ≤ log (b : ℝ) - log ((b : ℝ) - 1) := by
      have hpos : (0 : ℝ) < b / (b - 1) := div_pos (by linarith) (by linarith)
      have := one_sub_inv_le_log_of_pos hpos
      rw [log_div (by linarith) (by linarith), inv_div] at this
      have e : 1 - ((b : ℝ) - 1) / b = 1 / b := by field_simp; ring
      linarith
    push_cast
    simp only [add_sub_cancel_right]
    linarith

lemma log_68_lt : log 68 < 4.25 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have h1 : exp 4.25 = exp 1 ^ 4 * exp 0.25 := by
    rw [← exp_nat_mul, ← exp_add]; norm_num
  have h2 : (2.7182818283 : ℝ) ^ 4 < exp 1 ^ 4 :=
    pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by norm_num)
  have h3 : (1.25 : ℝ) ≤ exp 0.25 := by linarith [add_one_le_exp (0.25 : ℝ)]
  rw [h1]
  nlinarith [exp_pos 1, pow_pos (exp_pos 1) 4]

/-- For `u ≥ 66001`, the weights `1/T` over `T < u ≤ 67T - 1` sum to less than `4.25`. -/
lemma inner_le {u : ℕ} (hu : 66001 ≤ u) (s : Finset ℕ) :
    ∑ T ∈ s, (if T < u ∧ u + 1 ≤ 67 * T then 1 / (T : ℝ) else 0) ≤ 4.25 := by
  rw [← sum_filter]
  set q := u / 67
  have hq : 985 ≤ q := by omega
  calc ∑ T ∈ s with T < u ∧ u + 1 ≤ 67 * T, (1 / (T : ℝ))
      ≤ ∑ T ∈ Ico (q + 1) u, (1 / (T : ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro T hT
          simp only [mem_filter] at hT
          simp only [mem_Ico]
          omega
        · intros; positivity
    _ ≤ log ((u : ℝ) - 1) - log (((q + 1 : ℕ) : ℝ) - 1) :=
        sum_inv_Ico_le_log (by omega) (by omega)
    _ ≤ log 68 := by
        push_cast
        simp only [add_sub_cancel_right]
        have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
        have hle : (u : ℝ) - 1 ≤ 68 * q := by
          have : u ≤ 68 * q + 1 := by omega
          have : (u : ℝ) ≤ 68 * q + 1 := by exact_mod_cast this
          linarith
        have h1 : log ((u : ℝ) - 1) ≤ log (68 * q) :=
          log_le_log (by have : (66001 : ℝ) ≤ u := by exact_mod_cast hu
                         linarith) hle
        rw [log_mul (by norm_num) hq0.ne'] at h1
        linarith
    _ ≤ 4.25 := log_68_lt.le

/-- Averaging inequality, assuming the key inequality fails for every `T ≥ 1`. -/
lemma averaging (H : ∀ T Z : ℕ, 1 ≤ T → W * (67 * T - 1) * F T Z < 2 * #(Aset T))
    (Y : ℕ) :
    W * (67 - 1 / 66000) * (99 / 100) * #{u ∈ Ioc 6600000 Y | u ∈ S} ≤
      2 * 4.25 * #{u ∈ Ioc 66000 (67 * Y) | u ∈ S} := by
  set X : ℕ := 66000 with hXdef
  set U' := {u ∈ Ioc 6600000 Y | u ∈ S}
  set V := {u ∈ Ioc X (67 * Y) | u ∈ S}
  have hW := W_pos
  -- (a) the pointwise inequality, divided by `T`
  have ha : ∀ T ∈ Ico X Y, W * (67 - 1 / 66000) * F T Y ≤ 2 * (∑ _u ∈ Aset T, (1 / (T : ℝ))) := by
    intro T hT
    simp only [mem_Ico] at hT
    have hT1 : (66000 : ℝ) ≤ T := by exact_mod_cast hT.1
    have hTpos : (0 : ℝ) < T := by linarith
    have hF : 0 ≤ F T Y := sum_nonneg fun _ _ => by positivity
    have h := H T Y (by omega)
    rw [sum_const, nsmul_eq_mul]
    have hc : (67 - 1 / 66000 : ℝ) * T ≤ 67 * T - 1 := by
      have : (1 : ℝ) ≤ T / 66000 := by rw [le_div_iff₀ (by norm_num)]; linarith
      have e : (67 - 1 / 66000 : ℝ) * T = 67 * T - T / 66000 := by ring
      linarith
    have : W * (67 - 1 / 66000) * F T Y * T ≤ W * (67 * T - 1) * F T Y := by
      have := mul_le_mul_of_nonneg_left hc (mul_nonneg hW.le hF)
      nlinarith
    rw [← le_div_iff₀ hTpos] at this
    calc W * (67 - 1 / 66000) * F T Y ≤ W * (67 * T - 1) * F T Y / T := this
      _ ≤ 2 * #(Aset T) / T := by gcongr
      _ = 2 * (#(Aset T) * (1 / T)) := by ring
  -- (b) lower bound for the left side
  have hb : (99 / 100 : ℝ) * #U' ≤ ∑ T ∈ Ico X Y, F T Y := by
    calc (99 / 100 : ℝ) * #U' = ∑ _u ∈ U', (99 / 100 : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ U', ∑ T ∈ Ico X Y, (if T < u then 1 / (u : ℝ) else 0) := by
          apply sum_le_sum
          intro u hu
          simp only [U', mem_filter, mem_Ioc] at hu
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          have hfil : (Ico X Y).filter (· < u) = Ico X u := by
            ext T; simp only [mem_filter, mem_Ico]; omega
          rw [hfil, Nat.card_Ico, Nat.cast_sub (by omega)]
          have hu' : (6600001 : ℝ) ≤ u := by exact_mod_cast hu.1.1
          rw [mul_one_div, le_div_iff₀ (by linarith)]
          simp only [hXdef]
          push_cast
          linarith
      _ = ∑ T ∈ Ico X Y, ∑ u ∈ U', (if T < u then 1 / (u : ℝ) else 0) := sum_comm
      _ ≤ ∑ T ∈ Ico X Y, F T Y := by
          apply sum_le_sum
          intro T hT
          rw [← sum_filter, F]
          apply sum_le_sum_of_subset_of_nonneg
          · intro u hu
            simp only [U', mem_filter, mem_Ioc] at hu ⊢
            exact ⟨⟨hu.2, hu.1.1.2⟩, hu.1.2⟩
          · intros; positivity
  -- (c) upper bound for the right side
  have hc : ∑ T ∈ Ico X Y, ∑ _u ∈ Aset T, (1 / (T : ℝ)) ≤ 4.25 * #V := by
    calc ∑ T ∈ Ico X Y, ∑ _u ∈ Aset T, (1 / (T : ℝ))
        ≤ ∑ T ∈ Ico X Y, ∑ u ∈ V, (if T < u ∧ u + 1 ≤ 67 * T then 1 / (T : ℝ) else 0) := by
          apply sum_le_sum
          intro T hT
          simp only [mem_Ico] at hT
          rw [← sum_filter]
          apply sum_le_sum_of_subset_of_nonneg
          · intro u hu
            simp only [Aset, V, mem_filter, mem_Ioc] at hu ⊢
            refine ⟨⟨⟨by omega, by omega⟩, hu.2⟩, by omega, by omega⟩
          · intro _ _ _; exact div_nonneg zero_le_one (Nat.cast_nonneg _)
      _ = ∑ u ∈ V, ∑ T ∈ Ico X Y, (if T < u ∧ u + 1 ≤ 67 * T then 1 / (T : ℝ) else 0) := sum_comm
      _ ≤ ∑ _u ∈ V, (4.25 : ℝ) := by
          apply sum_le_sum
          intro u hu
          simp only [V, mem_filter, mem_Ioc] at hu
          exact inner_le (by omega) _
      _ = 4.25 * #V := by rw [sum_const, nsmul_eq_mul, mul_comm]
  -- (d) combine
  have hkey : W * (67 - 1 / 66000) * (99 / 100) * #U' ≤ 2 * 4.25 * #V := by
    have hpos : 0 ≤ W * (67 - 1 / 66000) := mul_nonneg hW.le (by norm_num)
    calc W * (67 - 1 / 66000) * (99 / 100) * #U'
        = W * (67 - 1 / 66000) * ((99 / 100) * #U') := by ring
      _ ≤ W * (67 - 1 / 66000) * ∑ T ∈ Ico X Y, F T Y := mul_le_mul_of_nonneg_left hb hpos
      _ = ∑ T ∈ Ico X Y, W * (67 - 1 / 66000) * F T Y := by rw [mul_sum]
      _ ≤ ∑ T ∈ Ico X Y, 2 * (∑ _u ∈ Aset T, (1 / (T : ℝ))) := sum_le_sum ha
      _ = 2 * ∑ T ∈ Ico X Y, ∑ _u ∈ Aset T, (1 / (T : ℝ)) := by rw [mul_sum]
      _ ≤ 2 * (4.25 * #V) := by linarith
      _ = 2 * 4.25 * #V := by ring
  exact hkey

lemma Ψ_le_add (a Y : ℕ) : Ψ Y ≤ Ψ a + #{u ∈ Ioc a Y | u ∈ S} := by
  unfold Ψ
  calc #{u ∈ Icc 1 Y | u ∈ S} ≤ #({u ∈ Icc 1 a | u ∈ S} ∪ {u ∈ Ioc a Y | u ∈ S}) := by
        apply card_le_card
        intro u hu
        simp only [mem_filter, mem_Icc, mem_union, mem_Ioc] at hu ⊢
        by_cases h : u ≤ a
        · exact Or.inl ⟨⟨hu.1.1, h⟩, hu.2⟩
        · exact Or.inr ⟨⟨by omega, hu.1.2⟩, hu.2⟩
    _ ≤ _ := card_union_le _ _

lemma card_le_Ψ (a Y : ℕ) : #{u ∈ Ioc a Y | u ∈ S} ≤ Ψ Y := by
  unfold Ψ
  apply card_le_card
  intro u hu
  simp only [mem_filter, mem_Icc, mem_Ioc] at hu ⊢
  exact ⟨⟨Nat.one_le_iff_ne_zero.2 (Nat.ne_zero_of_mem_smoothNumbers hu.2), hu.1.2⟩, hu.2⟩

/-- **Step 4.** Some `T ≥ 1` and `Z` satisfy `2·|A_T| ≤ W·(67T - 1)·F(T, Z)`. -/
theorem exists_good_T : ∃ T Z : ℕ, 1 ≤ T ∧ 2 * (#(Aset T) : ℝ) ≤ W * (67 * T - 1) * F T Z := by
  by_contra hcon
  push Not at hcon
  have H : ∀ T Z : ℕ, 1 ≤ T → W * (67 * T - 1) * F T Z < 2 * #(Aset T) :=
    fun T Z hT => hcon T Z hT
  set C : ℕ := Ψ 6600000
  obtain ⟨j, hj, hratio⟩ := exists_ratio_small (500 * C + 4)
  set Y := 67 ^ j
  have hav := averaging H Y
  -- bounds on the counting quantities
  have h1 : (Ψ Y : ℝ) ≤ C + #{u ∈ Ioc 6600000 Y | u ∈ S} := by exact_mod_cast Ψ_le_add _ _
  have h2 : (#{u ∈ Ioc 66000 (67 * Y) | u ∈ S} : ℝ) ≤ Ψ (67 ^ (j + 1)) := by
    have : 67 * Y = 67 ^ (j + 1) := by rw [pow_succ, mul_comm]
    rw [this]; exact_mod_cast card_le_Ψ _ _
  have h3 : ((500 * C + 4 + 1 : ℕ) : ℝ) ≤ Ψ Y :=
    by exact_mod_cast (Nat.succ_le_succ hj).trans (le_Ψ_67_pow j)
  have hC : (1 : ℝ) ≤ C := by exact_mod_cast one_le_Ψ (by norm_num)
  -- the constant on the left
  set c := W * (67 - 1 / 66000) * (99 / 100)
  have hc1 : (8.72 : ℝ) ≤ c := by
    have := W_lower
    simp only [c]; nlinarith
  have hc2 : c ≤ 67 := by
    have := W_le_one; have := W_pos
    simp only [c]; nlinarith
  have hU0 : (0 : ℝ) ≤ #{u ∈ Ioc 6600000 Y | u ∈ S} := Nat.cast_nonneg _
  -- c (Ψ Y - C) ≤ c · #U' ≤ 8.5 · Ψ(67Y) ≤ 8.585 Ψ Y
  have h4 : c * ((Ψ Y : ℝ) - C) ≤ 8.585 * Ψ Y := by
    calc c * ((Ψ Y : ℝ) - C) ≤ c * #{u ∈ Ioc 6600000 Y | u ∈ S} :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ 2 * 4.25 * #{u ∈ Ioc 66000 (67 * Y) | u ∈ S} := hav
      _ ≤ 2 * 4.25 * (1.01 * Ψ Y) := by linarith
      _ = 8.585 * Ψ Y := by ring
  push_cast at h3
  nlinarith

end Erdos488
