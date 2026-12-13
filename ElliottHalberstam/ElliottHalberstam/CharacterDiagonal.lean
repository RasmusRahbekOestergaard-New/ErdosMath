import ElliottHalberstam.LargeConductor

/-!
# Stage 8. The diagonal of the large-conductor character sum

After squaring the wave, equal characters contribute the sum of the
squared norms. A dyadic large sieve bounds this contribution throughout
the range Q ≤ x^θ for every fixed θ < 1.
-/

open Finset ArithmeticFunction
open scoped Classical

namespace ElliottHalberstam

/-- Energy at primitive modulus d. -/
noncomputable def primitiveEnergy (x : ℝ) (d : ℕ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ d with χ.IsPrimitive, ‖psiChar x χ‖ ^ 2

theorem primitiveEnergy_nonneg (x : ℝ) (d : ℕ) : 0 ≤ primitiveEnergy x d :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The diagonal in the squared, unnormalised large-conductor wave. -/
noncomputable def characterDiagonal (x : ℝ) (D q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q) with D < χ.conductor,
      ‖psiChar x χ.primitiveCharacter‖ ^ 2

theorem characterDiagonal_nonneg (x : ℝ) (D q : ℕ) : 0 ≤ characterDiagonal x D q := by
  unfold characterDiagonal
  split
  · exact le_rfl
  · exact sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Normalised square root, in the same units as ELarge. -/
noncomputable def diagonalRoot (x : ℝ) (D q : ℕ) : ℝ :=
  √(characterDiagonal x D q) / (q.totient : ℝ)

theorem diagonalRoot_nonneg (x : ℝ) (D q : ℕ) : 0 ≤ diagonalRoot x D q :=
  div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)

/-- The large sieve applied to the von Mangoldt coefficients. -/
theorem primitiveEnergy_sieve {x : ℝ} (hx : 2 < x) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ d ∈ Icc 1 Q, (d : ℝ) / d.totient * primitiveEnergy x d ≤
      (8 * x + 5 * (Q : ℝ) ^ 2) * (x * Real.log x ^ 2) := by
  let N := ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  have hN : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  let a := fun n : ℕ ↦ (Λ n : ℂ)
  have he (d : ℕ) (χ : DirichletCharacter ℂ d) :
      psiChar x χ = ∑ n ∈ range (N + 1), a n * χ ((0 + n : ℤ) : ZMod d) := by
    rw [sum_range_succ_eq_sum_Ioc _ (by simp [a])]
    simp [a, N, psiChar]
  have ha : ∑ n ∈ range (N + 1), ‖a n‖ ^ 2 ≤ x * Real.log x ^ 2 := by
    rw [sum_range_succ_eq_sum_Ioc _ (by simp [a])]
    calc
      _ ≤ ∑ _n ∈ Ioc 0 N, Real.log x ^ 2 := by
        refine sum_le_sum fun n hn ↦ ?_
        obtain ⟨hn₀, hnN⟩ := mem_Ioc.mp hn
        rw [show a n = (Λ n : ℂ) from rfl, Complex.norm_real,
          Real.norm_of_nonneg vonMangoldt_nonneg]
        exact pow_le_pow_left₀ vonMangoldt_nonneg (vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hn₀) ((Nat.cast_le.mpr hnN).trans hN))) _
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
        exact mul_le_mul_of_nonneg_right hN (sq_nonneg _)
  unfold primitiveEnergy
  simp_rw [he]
  refine (largeSieve_characters hQ 0 (N + 1) a).trans ?_
  refine mul_le_mul ?_ ha (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  push_cast
  linarith

/-- On a dyadic block trade the sieve weight d/φ(d) for 1/φ(d). -/
theorem primitiveEnergy_block {x : ℝ} (hx : 2 < x) {R M Q : ℕ}
    (hR : 1 ≤ R) (hRM : R ≤ M) (hMQ : M ≤ Q) :
    ∑ d ∈ Ioc M (2 * M), (d.totient : ℝ)⁻¹ * primitiveEnergy x d ≤
      (8 * x / R + 20 * Q) * (x * Real.log x ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hR.trans hRM
  calc
    _ ≤ ∑ d ∈ Icc 1 (2 * M), (1 / (M : ℝ)) * ((d : ℝ) / d.totient * primitiveEnergy x d) := by
      refine (sum_le_sum fun d hd ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg
        (fun d hd ↦ by simp only [mem_Ioc, mem_Icc] at hd ⊢; omega)
        fun d _ _ ↦ mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (primitiveEnergy_nonneg _ _)))
      have hd' := mem_Ioc.mp hd
      have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
      have hMd : (M : ℝ) ≤ d := by exact_mod_cast hd'.1.le
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (primitiveEnergy_nonneg _ _)
      rw [one_div, inv_mul_eq_div, div_div, inv_eq_one_div, div_le_div_iff₀ hφ (by positivity)]
      nlinarith
    _ ≤ 1 / (M : ℝ) * ((8 * x + 5 * ((2 * M : ℕ) : ℝ) ^ 2) * (x * Real.log x ^ 2)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (primitiveEnergy_sieve hx (by omega)) (by positivity)
    _ = (8 * x / M + 20 * M) * (x * Real.log x ^ 2) := by
      push_cast
      field_simp
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by positivity)
      · exact div_le_div_of_nonneg_left (by positivity) hR0 (by exact_mod_cast hRM)
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hMQ) (by norm_num)

/-- A finite estimate for the weighted primitive tail. -/
theorem primitiveEnergy_tail {x : ℝ} (hx : 2 < x) {R : ℕ} (hR : 1 ≤ R) (Q : ℕ) :
    ∑ d ∈ Ioc R Q, (d.totient : ℝ)⁻¹ * primitiveEnergy x d ≤
      (Nat.log 2 Q + 1 : ℕ) * ((8 * x / R + 20 * Q) * (x * Real.log x ^ 2)) := by
  have hx0 : 0 < x := by linarith
  let J := Nat.log 2 Q + 1
  have hQJ : Q ≤ 2 ^ J * R :=
    (Nat.lt_pow_succ_log_self (by norm_num) Q).le.trans (Nat.le_mul_of_pos_right _ hR)
  let f := fun d : ℕ ↦ if d ≤ Q then (d.totient : ℝ)⁻¹ * primitiveEnergy x d else 0
  have hf0 (d) : 0 ≤ f d := by
    unfold f
    split
    · exact mul_nonneg (by positivity) (primitiveEnergy_nonneg _ _)
    · exact le_rfl
  have hfle (d) : f d ≤ (d.totient : ℝ)⁻¹ * primitiveEnergy x d := by
    unfold f
    split
    · exact le_rfl
    · exact mul_nonneg (by positivity) (primitiveEnergy_nonneg _ _)
  calc
    _ = ∑ d ∈ Ioc R Q, f d := sum_congr rfl fun d hd ↦ by simp [f, (mem_Ioc.mp hd).2]
    _ ≤ ∑ d ∈ Ioc R (2 ^ J * R), f d :=
      sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl hQJ) fun d _ _ ↦ hf0 d
    _ = ∑ j ∈ range J, ∑ d ∈ Ioc (2 ^ j * R) (2 * (2 ^ j * R)), f d := (sum_dyadic f R J).symm
    _ ≤ ∑ _j ∈ range J, (8 * x / R + 20 * Q) * (x * Real.log x ^ 2) := by
      refine sum_le_sum fun j _ ↦ ?_
      let M := 2 ^ j * R
      have hRM : R ≤ M := Nat.le_mul_of_pos_left R (by positivity)
      rcases le_or_gt Q M with h | h
      · refine le_of_eq_of_le (sum_eq_zero fun d hd ↦ ?_) (by positivity)
        have h' : M < d := (mem_Ioc.mp hd).1
        simp [f, show ¬ d ≤ Q by omega]
      · exact (sum_le_sum fun d _ ↦ hfle d).trans (primitiveEnergy_block hx hR hRM h.le)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Count each primitive inducer once at each multiple of its conductor. -/
theorem sum_characterDiagonal_le (x : ℝ) (D Q : ℕ) :
    ∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹ * characterDiagonal x D q ≤
      (∑ k ∈ Icc 1 Q, (k.totient : ℝ)⁻¹) *
        ∑ d ∈ Ioc (max 1 D) Q, (d.totient : ℝ)⁻¹ * primitiveEnergy x d := by
  let G : CharPair → ℝ := fun s ↦ if D < s.1 then ‖psiChar x s.2‖ ^ 2 else 0
  let P := fun d : ℕ ↦ if D < d then primitiveEnergy x d else 0
  have hG (s) : 0 ≤ G s := by unfold G; split <;> positivity
  have hP (d) : 0 ≤ P d := by
    unfold P
    split
    · exact primitiveEnergy_nonneg _ _
    · exact le_rfl
  have hq (q : ℕ) [NeZero q] :
      characterDiagonal x D q ≤ ∑ d ∈ q.divisors with 2 ≤ d, P d := by
    rw [characterDiagonal, dif_neg (NeZero.ne q)]
    calc
      _ = ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), G (primitivePair χ) := by
        rw [sum_filter]
        rfl
      _ ≤ _ := by
        refine (sum_ne_one_le_sum_divisors G hG).trans ?_
        refine sum_le_sum fun d _ ↦ ?_
        by_cases hd : D < d <;> simp [G, P, primitiveEnergy, hd]
  refine le_trans ?_ ((sum_divisors_weight_le Q P hP).trans (le_of_eq ?_))
  · refine sum_le_sum fun q h ↦ ?_
    have := (mem_Icc.mp h).1
    have : NeZero q := ⟨by omega⟩
    exact mul_le_mul_of_nonneg_left (hq q) (by positivity)
  · have hs : Ioc (max 1 D) Q = (Icc 2 Q).filter (D < ·) := by
      ext d; simp only [mem_Ioc, mem_filter, mem_Icc]; omega
    rw [hs, sum_filter]
    congr 1
    refine sum_congr rfl fun d _ ↦ ?_
    by_cases h : D < d <;> simp [P, h]

/-- Cauchy–Schwarz with reciprocal totients, followed by the large sieve. -/
theorem sum_diagonalRoot_sq_le {x : ℝ} (hx : 2 < x) (D Q : ℕ) (hQ : (Q : ℝ) ≤ x) :
    (∑ q ∈ Icc 1 Q, diagonalRoot x D q) ^ 2 ≤
      192 * x * (Real.log x ^ 7 * (8 * x / (max 1 D : ℕ) + 20 * Q)) := by
  let w := fun q : ℕ ↦ (q.totient : ℝ)⁻¹
  let f := fun q : ℕ ↦ w q * characterDiagonal x D q
  have hw (q) : 0 ≤ w q := by unfold w; positivity
  have hf (q) : 0 ≤ f q := mul_nonneg (hw _) (characterDiagonal_nonneg _ _ _)
  have hc : ∑ q ∈ Icc 1 Q, diagonalRoot x D q ≤
      √(∑ q ∈ Icc 1 Q, w q) * √(∑ q ∈ Icc 1 Q, f q) := by
    refine le_trans (le_of_eq ?_) (Real.sum_sqrt_mul_sqrt_le _ hw hf)
    refine sum_congr rfl fun q _ ↦ ?_
    unfold f
    rw [Real.sqrt_mul (hw q), ← mul_assoc, Real.mul_self_sqrt (hw q)]
    exact (inv_mul_eq_div _ _).symm
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have h := pow_le_pow_left₀ (sum_nonneg fun q _ ↦ diagonalRoot_nonneg x D q) hc 2
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun q _ ↦ hw q),
    Real.sq_sqrt (sum_nonneg fun q _ ↦ hf q)] at h
  have hs : ∑ q ∈ Icc 1 Q, w q ≤ 8 * Real.log x ^ 2 := sum_inv_totient_le_sq hx hQ
  have ht := primitiveEnergy_tail hx (show 1 ≤ max 1 D from le_max_left _ _) Q
  have htail := ht.trans (mul_le_mul_of_nonneg_right (natLog_add_one_le hx hQ) (by positivity))
  have hm := (sum_characterDiagonal_le x D Q).trans
    (mul_le_mul hs htail (sum_nonneg fun d _ ↦
      mul_nonneg (by positivity) (primitiveEnergy_nonneg _ _)) (by positivity))
  exact h.trans ((mul_le_mul hs hm (sum_nonneg fun q _ ↦ hf q) (by positivity)).trans_eq (by ring))

/-- The diagonal is negligible at every fixed level below one. The choice
B = 2A + 7 accounts for the square root and all logarithmic losses. -/
theorem diagonalRoot_saving {θ A : ℝ} (hθ : θ < 1) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, diagonalRoot x ⌊Real.log x ^ (A + A + 7)⌋₊ q ≤
        C * x / Real.log x ^ A := by
  obtain ⟨K, hK, hk⟩ := absorb 7 hθ (show 0 < A + A by linarith)
  refine ⟨√(192 * (16 + 20 * K)), by positivity, fun x hx ↦ ?_⟩
  let L := Real.log x
  let D := ⌊L ^ (A + A + 7)⌋₊
  let Q := ⌊x ^ θ⌋₊
  have hx0 : 0 < x := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hQ : (Q : ℝ) ≤ x ^ θ := Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hQx : (Q : ℝ) ≤ x := hQ.trans
    ((Real.rpow_le_rpow_of_exponent_le (by linarith) hθ.le).trans_eq (Real.rpow_one x))
  have hR : (0 : ℝ) < (max 1 D : ℕ) := by exact_mod_cast (show 0 < max 1 D by omega)
  have hd : L ^ (A + A + 7) ≤ 2 * ((max 1 D : ℕ) : ℝ) := by
    have h₁ : L ^ (A + A + 7) < (D : ℝ) + 1 := Nat.lt_floor_add_one _
    have h₂ : (D : ℝ) ≤ (max 1 D : ℕ) := by exact_mod_cast le_max_right 1 D
    have h₃ : (1 : ℝ) ≤ (max 1 D : ℕ) := by exact_mod_cast le_max_left 1 D
    linarith
  have h₁ : L ^ 7 * (8 * x / (max 1 D : ℕ)) ≤ 16 * (x / L ^ (A + A)) := by
    calc
      _ ≤ L ^ 7 * (8 * x / (L ^ (A + A + 7) / 2)) := by
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) (by positivity)
      _ = _ := by
        rw [Real.rpow_add hL, show L ^ (7 : ℝ) = L ^ (7 : ℕ) by simp]
        field_simp
        ring
  have h₂ : L ^ 7 * Q ≤ K * (x / L ^ (A + A)) :=
    (mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ L ^ 7)).trans (hk x hx)
  have hb : L ^ 7 * (8 * x / (max 1 D : ℕ) + 20 * Q) ≤
      (16 + 20 * K) * (x / L ^ (A + A)) := by linarith only [h₁, h₂]
  have hs := (sum_diagonalRoot_sq_le hx D Q hQx).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))
  change (∑ q ∈ Icc 1 Q, diagonalRoot x D q) ≤ √(192 * (16 + 20 * K)) * x / L ^ A
  refine le_of_sq_le_sq ?_ (by positivity)
  refine hs.trans_eq ?_
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.rpow_add hL]
  ring

end ElliottHalberstam
