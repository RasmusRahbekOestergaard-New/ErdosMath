/-
The model sums `T(N, β) = ∑_{n ≤ N} e(nβ)` over shifted roots of unity.
-/
import ThreePrimes.MajorArcs

/-!
# Shifted circle identities for `T`

For the major arcs we need the analogues of `circle_identity` and `parseval` for the model
sum `T(N, β) = ∑_{n ≤ N} e(nβ)`, evaluated at the shifted points `j/M − θ`:

* `T_cube_identity`: `∑_{j < M} T(N, j/M − θ)³ e(−N(j/M − θ)) = M K₃(N)` for `M > 2N`, where
  `K₃(N) = #{(a, b, c) ∈ [1, N]³ : a + b + c = N}`;
* `T_parseval`: `∑_{j < M} |T(N, j/M − θ)|² = M N` for `M > N`;
* `K3_ge`: `K₃(N) ≥ ⌊N/3⌋²`;
* `S_add_int`, `T_add_int`: both sums have period `1`;
* `norm_T_le`: `|T(N, β)| ≤ 1/(2‖β‖)`.
-/

open Finset ArithmeticFunction ElliottHalberstam

namespace ThreePrimes

/-- `K₃(N) = #{(a, b, c) ∈ [1, N]³ : a + b + c = N}`. -/
noncomputable def K3 (N : ℕ) : ℝ :=
  ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N, if a + b + c = N then (1 : ℝ) else 0

theorem e_intCast_mul (n : ℕ) (k : ℤ) : e (n * k) = 1 := by
  rw [e_eq_eC, show ((n : ℝ) * k) = ((n * k : ℤ) : ℝ) by push_cast; ring]
  exact eC_intCast _

theorem S_add_int (N : ℕ) (α : ℝ) (k : ℤ) : S N (α + k) = S N α := by
  unfold S
  refine sum_congr rfl fun n _ ↦ ?_
  rw [mul_add, e_add, e_intCast_mul, mul_one]

theorem T_add_int (N : ℕ) (β : ℝ) (k : ℤ) : T N (β + k) = T N β := by
  unfold T
  refine sum_congr rfl fun n _ ↦ ?_
  rw [mul_add, e_add, e_intCast_mul, mul_one]

theorem norm_T_le (N : ℕ) (β : ℝ) : ‖T N β‖ * (2 * distInt β) ≤ 1 :=
  norm_sum_Ioc_e_mul_distInt_le 0 N β

theorem norm_T_le_card (N : ℕ) (β : ℝ) : ‖T N β‖ ≤ N := by
  have := norm_sum_Ioc_e_le 0 N β
  simpa [T] using this

theorem T_cube_mul_e (N M j : ℕ) (θ : ℝ) :
    T N (j / M - θ) ^ 3 * e (-(N * (j / M - θ))) =
      ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N,
        e (((a : ℝ) + b + c - N) * j / M) * e (-(((a : ℝ) + b + c - N) * θ)) := by
  simp only [T, pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_
  rw [← e_add, ← e_add, ← e_add, ← e_add]
  congr 1
  ring

/-- **Shifted circle identity** for `T`. -/
theorem T_cube_identity {N M : ℕ} (hM : 2 * N < M) (θ : ℝ) :
    ∑ j ∈ range M, T N (j / M - θ) ^ 3 * e (-(N * (j / M - θ))) = M * K3 N := by
  have hM0 : 0 < M := by omega
  simp_rw [T_cube_mul_e]
  rw [sum_comm]
  simp_rw [sum_comm (s := range M) (γ := ℕ)]
  simp_rw [← sum_mul]
  have key : ∀ a ∈ Ioc 0 N, ∀ b ∈ Ioc 0 N, ∀ c ∈ Ioc 0 N,
      (∑ j ∈ range M, e (((a : ℝ) + b + c - N) * j / M)) * e (-(((a : ℝ) + b + c - N) * θ)) =
        if a + b + c = N then (M : ℂ) else 0 := by
    intro a ha b hb c hc
    simp only [mem_Ioc] at ha hb hc
    have := sum_e_int_mul_div hM0 (a + b + c - N : ℤ)
    push_cast at this ⊢
    rw [this]
    have habs : |((a : ℤ) + b + c - N)| < M := by
      rw [abs_lt]
      constructor <;> omega
    by_cases h : a + b + c = N
    · have h0 : (a : ℤ) + b + c - N = 0 := by omega
      have h0' : (a : ℝ) + b + c - N = 0 := by exact_mod_cast h0
      simp [h, h0, h0', e_zero]
    · have : ¬ (M : ℤ) ∣ (a : ℤ) + b + c - N := by
        rw [dvd_iff_eq_zero_of_abs_lt habs]; omega
      simp [h, this]
  rw [K3]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun c hc ↦ ?_
  rw [key a ha b hb c hc]
  split_ifs <;> simp

/-- **Shifted Parseval** for `T`. -/
theorem T_parseval {N M : ℕ} (hM : N < M) (θ : ℝ) :
    ∑ j ∈ range M, ‖T N (j / M - θ)‖ ^ 2 = M * N := by
  have hM0 : 0 < M := by omega
  apply Complex.ofReal_injective
  push_cast
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [← Complex.ofReal_pow, hsq]
  have hT : ∀ j : ℕ, T N (j / M - θ) * (starRingEnd ℂ) (T N (j / M - θ)) =
      ∑ m ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N,
        e (((m - n : ℤ) : ℝ) * j / M) * e (-(((m - n : ℤ) : ℝ) * θ)) := by
    intro j
    simp only [T, map_sum, sum_mul_sum]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
    rw [← e_neg, ← e_add, ← e_add]
    congr 1
    push_cast
    ring
  simp_rw [hT]
  rw [sum_comm]
  simp_rw [sum_comm (s := range M) (γ := ℕ)]
  simp_rw [← sum_mul]
  have hinner : ∀ m ∈ Ioc 0 N, ∀ n ∈ Ioc 0 N,
      (∑ j ∈ range M, e (((m - n : ℤ) : ℝ) * j / M)) * e (-(((m - n : ℤ) : ℝ) * θ)) =
        if n = m then (M : ℂ) else 0 := by
    intro m hm n hn
    simp only [mem_Ioc] at hm hn
    rw [sum_e_int_mul_div hM0 (m - n : ℤ)]
    have habs : |((m : ℤ) - n)| < M := by
      rw [abs_lt]
      constructor <;> omega
    by_cases h : n = m
    · subst h
      simp [e_zero]
    · have : ¬ (M : ℤ) ∣ (m : ℤ) - n := by
        rw [dvd_iff_eq_zero_of_abs_lt habs]; omega
      simp [this, h]
  rw [sum_congr rfl fun m hm ↦ sum_congr rfl fun n hn ↦ hinner m hm n hn]
  simp only [sum_ite_eq']
  rw [sum_congr rfl fun m hm ↦ if_pos hm]
  simp [mul_comm]

/-- `K₃(N) ≥ ⌊N/3⌋²`. -/
theorem K3_ge (N : ℕ) : ((N / 3 : ℕ) : ℝ) ^ 2 ≤ K3 N := by
  set k := N / 3
  have hk : 3 * k ≤ N := Nat.mul_div_le N 3
  unfold K3
  have hnn : ∀ a ∈ Ioc 0 N, 0 ≤ ∑ b ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N,
      if a + b + c = N then (1 : ℝ) else 0 := fun a _ ↦
    sum_nonneg fun b _ ↦ sum_nonneg fun c _ ↦ by split_ifs <;> norm_num
  have hsub : Ioc 0 k ⊆ Ioc 0 N := Ioc_subset_Ioc_right (by omega)
  calc ((k : ℕ) : ℝ) ^ 2 = ∑ a ∈ Ioc 0 k, ∑ b ∈ Ioc 0 k, (1 : ℝ) := by
        simp [sq]
    _ ≤ ∑ a ∈ Ioc 0 k, ∑ b ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N,
          if a + b + c = N then (1 : ℝ) else 0 := by
        refine sum_le_sum fun a ha ↦ ?_
        calc ∑ b ∈ Ioc 0 k, (1 : ℝ)
            = ∑ b ∈ Ioc 0 k, ∑ c ∈ Ioc 0 N, if a + b + c = N then (1 : ℝ) else 0 := by
              refine sum_congr rfl fun b hb ↦ ?_
              have ha' := mem_Ioc.1 ha
              have hb' := mem_Ioc.1 hb
              have hc : N - a - b ∈ Ioc 0 N := mem_Ioc.2 ⟨by omega, by omega⟩
              rw [sum_eq_single_of_mem (N - a - b) hc]
              · rw [if_pos (by omega)]
              · intro c _ hne
                rw [if_neg (by omega)]
          _ ≤ ∑ b ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N, if a + b + c = N then (1 : ℝ) else 0 :=
              sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦
                sum_nonneg fun c _ ↦ by split_ifs <;> norm_num
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun a ha _ ↦ hnn a ha

end ThreePrimes
