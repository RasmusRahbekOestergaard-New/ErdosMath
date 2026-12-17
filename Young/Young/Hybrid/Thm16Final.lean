/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Thm16Smooth
import Young.Hybrid.Reduction

/-!
# Young's Theorem 1.6, assembled

* `Theorem16''`: Theorem 1.6 in the range `N ≤ Q²kT`, with the `ε`-window of `\bar{Δ'}` taken
  as `W = (QkTN)^ε` (`DeltaPrimeWin`). Young's proof inflates `R` and `U` by `(QkTN)^{O(ε)}`,
  which this window absorbs; the window `(Q₀²kTN)^ε` of `Theorem16'` (with `Q₀ = N/(kQT)`) can
  be smaller than `1` and then says nothing.
* `theorem16''_prim`: **Theorem 1.6 for primitive `θ`**, from the smooth bound
  `exists_smooth_core`, with the edge cases (small `QkTN`, `Y > Q/4`, `T < 2`) done separately.
* `h1_caseI''`, `theorem11_of_prim''`: the bootstrap with `Theorem16''`, so Theorem 1.1 follows
  from Theorem 1.5 (`Theorem15' primΘ`) alone: `theorem11_of_theorem15'`.
-/

open Finset Real

namespace Young.Hybrid

variable {Θ : ThetaSel}

/-- `\bar{Δ'}(Q₀, k, T, N) ≤ D` with window `W`: `Δ'(R, k, U, M) ≤ D` for `Q₀ ≤ R ≤ Q₀W`,
`T ≤ U ≤ TW`, `N ≤ M ≤ NW`. -/
def DeltaPrimeWin (W Q₀ : ℝ) (k : ℕ) (T N D : ℝ) : Prop :=
  ∀ R U M : ℝ, Q₀ ≤ R → R ≤ Q₀ * W → T ≤ U → U ≤ T * W → N ≤ M → M ≤ N * W →
    DeltaPrimeBound R k U M D

/-- **Young's Theorem 1.6** in the range `N ≤ Q²kT`, with the window `W = (QkTN)^ε`:
`Δ_Θ(Q, k, T, N) ≪ (QkTN)^ε [Q²kT + (Q²kT/N) \bar{Δ'}(N/(kQT), k, T, N)]`. -/
def Theorem16'' (Θ : ThetaSel) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N →
    N ≤ Q ^ 2 * k * T → ∀ D : ℝ, 0 ≤ D →
      DeltaPrimeWin ((Q * k * T * N) ^ ε) (N / (k * Q * T)) k T N D →
        YoungBound Θ Q k T N (C * (Q * k * T * N) ^ ε * (Q ^ 2 * k * T + Q ^ 2 * k * T / N * D))

theorem youngSum_allΘ (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) :
    youngSum allΘ Q k T N α = youngSumAll Q k T N α := by
  unfold youngSum youngSumAll lamΘ allΘ
  simp

theorem youngBound_of_all {Q : ℝ} {k : ℕ} {T N D : ℝ} (h : YoungBound allΘ Q k T N D) :
    YoungBound Θ Q k T N D := fun α ↦
  (youngSum_le_all Θ Q k T N α).trans ((youngSum_allΘ Q k T N α).symm.le.trans (h α))

theorem YWeight.exists_bound (w : YWeight) : ∃ Bw : ℝ, ∀ x, w.w x ≤ Bw := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    w.continuous.continuousOn
  refine ⟨max B 0, fun x ↦ ?_⟩
  by_cases hx : w.w x = 0
  · rw [hx]; exact le_max_right _ _
  · obtain ⟨h1, h2⟩ := w.supp x hx
    have := hB x ⟨h1.le, h2.le⟩
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))

/-- `log₂ N + 1 ≪_η N^η`. -/
theorem natLog_floor_le {N η : ℝ} (hN : 1 ≤ N) (hη : 0 < η) :
    ((Nat.log 2 ⌊N⌋₊ + 1 : ℕ) : ℝ) ≤ (2 / η + 1) * N ^ η := by
  set L := Nat.log 2 ⌊N⌋₊ with hLdef
  have hf : ⌊N⌋₊ ≠ 0 := by have := Nat.floor_pos.mpr hN; omega
  have h2L : (2 : ℝ) ^ L ≤ N := by
    have := Nat.pow_log_le_self 2 hf
    calc (2 : ℝ) ^ L = ((2 ^ L : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ⌊N⌋₊ := by exact_mod_cast this
      _ ≤ N := Nat.floor_le (by linarith)
  have hlog : (L : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2L
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlN : Real.log N ≤ N ^ η / η := Real.log_le_rpow_div (by linarith) hη
  have hNη : 1 ≤ N ^ η := Real.one_le_rpow hN hη.le
  have h0 : (0 : ℝ) ≤ L := by positivity
  have hL : (L : ℝ) ≤ 2 / η * N ^ η := by
    have h1 : (L : ℝ) * (1 / 2) ≤ (L : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hl2.le h0
    have h2 : N ^ η / η * 2 = 2 / η * N ^ η := by ring
    linarith
  push_cast
  rw [add_mul, one_mul]
  linarith

/-- The trivial bound when `QkTN` is bounded. -/
theorem trivial_case_le {Q T N : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T) (hN : 1 ≤ N)
    {ε K : ℝ} (hε : 0 < ε) (hZ : (Q * k * T * N) ^ (ε / 2) ≤ K) :
    6200 * (1 + Real.log N) * (1 + Real.log T) * (Q ^ 2 * k * T * Real.sqrt N + N) ≤
      49600 * K ^ (10 / ε) := by
  obtain ⟨hZ1, hQZ, hkZ, hTZ, hNZ⟩ := le_prod_facts hQ hk hT hN
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set Z := Q * k * T * N with hZdef
  have hlN : 1 + Real.log N ≤ 2 * Z := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N); linarith
  have hlT : 1 + Real.log T ≤ 2 * Z := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < T); linarith
  have hlN0 : 0 ≤ 1 + Real.log N := by have := Real.log_nonneg hN; linarith
  have hlT0 : 0 ≤ 1 + Real.log T := by have := Real.log_nonneg hT; linarith
  have hsq : Real.sqrt N ≤ Z := by
    have : Real.sqrt N ≤ N := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    linarith
  have hQkT : Q * k * T ≤ Z := by
    rw [hZdef]; exact le_mul_of_one_le_right (by positivity) hN
  have hA : Q ^ 2 * k * T ≤ Z * Z := by
    have : Q ^ 2 * k * T = Q * (Q * k * T) := by ring
    rw [this]; exact mul_le_mul hQZ hQkT (by positivity) (by linarith)
  have hB : Q ^ 2 * k * T * Real.sqrt N + N ≤ 2 * Z ^ 3 := by
    have h1 : Q ^ 2 * k * T * Real.sqrt N ≤ Z * Z * Z :=
      mul_le_mul hA hsq (Real.sqrt_nonneg _) (by positivity)
    have h2 : Z ≤ Z * Z * Z := by
      have : 1 ≤ Z * Z := one_le_mul_of_one_le_of_one_le hZ1 hZ1
      nlinarith
    have : Z * Z * Z = Z ^ 3 := by ring
    linarith
  have h5 : Z ^ 5 ≤ K ^ (10 / ε) := by
    have : Z ^ 5 = (Z ^ (ε / 2)) ^ (10 / ε) := by
      rw [← Real.rpow_mul (by linarith)]
      have : ε / 2 * (10 / ε) = ((5 : ℕ) : ℝ) := by field_simp; norm_num
      rw [this, Real.rpow_natCast]
    rw [this]
    exact Real.rpow_le_rpow (by positivity) hZ (by positivity)
  calc 6200 * (1 + Real.log N) * (1 + Real.log T) * (Q ^ 2 * k * T * Real.sqrt N + N)
      ≤ 6200 * (2 * Z) * (2 * Z) * (2 * Z ^ 3) := by
        gcongr
    _ = 49600 * Z ^ 5 := by ring
    _ ≤ 49600 * K ^ (10 / ε) := by gcongr

/-- The arithmetic of the main case. -/
theorem main_final_arith {C₀ c L2 P P' E F R A A' N D : ℝ} (hC₀ : 0 ≤ C₀) (hc : 0 ≤ c)
    (hL2 : L2 ≤ c * E) (hP' : P' ≤ 4 ^ 20 * P) (hP'0 : 0 ≤ P') (hP1 : 1 ≤ P)
    (hR : R ≤ 1) (hR0 : 0 ≤ R) (hEP : E * P ≤ F) (hA' : A' ≤ 4 * A) (hA'0 : 0 ≤ A')
    (hA : 1 ≤ A) (hN : 0 < N) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    4 * (C₀ * L2 * (P' * (A' + A' / N * D) + R)) ≤
      4 * C₀ * c * (4 ^ 21 + 1) * F * (A + A / N * D) := by
  set S := A + A / N * D with hS
  have hAND : 0 ≤ A / N * D := by have : 0 ≤ A := by linarith
                                  positivity
  have hAS : A ≤ S := by linarith
  have h1 : A' + A' / N * D ≤ 4 * S := by
    have h2 : A' / N * D ≤ 4 * A / N * D := by gcongr
    have h3 : 4 * A / N * D = 4 * (A / N * D) := by ring
    linarith
  have hS0 : 0 ≤ S := by linarith
  have h2 : P' * (A' + A' / N * D) ≤ 4 ^ 20 * P * (4 * S) :=
    mul_le_mul hP' h1 (by positivity) (by positivity)
  have hPS : 1 ≤ P * S := one_le_mul_of_one_le_of_one_le hP1 (hA.trans hAS)
  have h3 : P' * (A' + A' / N * D) + R ≤ (4 ^ 21 + 1) * P * S := by
    have e1 : (4 : ℝ) ^ 20 * P * (4 * S) = 4 ^ 21 * (P * S) := by ring
    have e2 : ((4 : ℝ) ^ 21 + 1) * P * S = 4 ^ 21 * (P * S) + P * S := by ring
    linarith
  have h4 : L2 * (P' * (A' + A' / N * D) + R) ≤ c * E * ((4 ^ 21 + 1) * P * S) :=
    mul_le_mul hL2 h3 (by positivity) (by positivity)
  have h5 : c * E * ((4 ^ 21 + 1) * P * S) ≤ c * (4 ^ 21 + 1) * F * S := by
    have : c * E * ((4 ^ 21 + 1) * P * S) = c * (4 ^ 21 + 1) * (E * P) * S := by ring
    rw [this]; gcongr
  calc 4 * (C₀ * L2 * (P' * (A' + A' / N * D) + R))
      = 4 * C₀ * (L2 * (P' * (A' + A' / N * D) + R)) := by ring
    _ ≤ 4 * C₀ * (c * (4 ^ 21 + 1) * F * S) := mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity)
    _ = 4 * C₀ * c * (4 ^ 21 + 1) * F * S := by ring

/-! ### Theorem 1.6 -/

set_option maxHeartbeats 1600000 in
/-- **Young's Theorem 1.6** for primitive `θ` (the case Young's Section 5 treats). -/
theorem theorem16''_prim : Theorem16'' primΘ := by
  intro ε hε
  set η := min (ε / 50) (1 / 2) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη50 : 50 * η ≤ ε := by have := min_le_left (ε / 50) (1 / 2); linarith
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  set n := ⌈41 / η⌉₊ + 1 with hn
  have hnη : 41 ≤ (n : ℝ) * η := by
    have h1 : 41 / η ≤ ⌈41 / η⌉₊ := Nat.le_ceil _
    have h2 : (n : ℝ) = ⌈41 / η⌉₊ + 1 := by rw [hn]; push_cast; ring
    have h3 : 41 / η * η = 41 := by field_simp
    have h4 : 41 / η * η ≤ (n : ℝ) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    linarith
  obtain ⟨w⟩ := exists_yWeight
  obtain ⟨Bw, hBw⟩ := w.exists_bound
  obtain ⟨C₀, hC₀, hcore⟩ := exists_smooth_core w Bw hBw hη hη1 n
  set c := (2 / η + 1) ^ 2 with hc
  set K := (2 : ℝ) ^ 15 with hK
  set Ct := 49600 * K ^ (10 / ε) with hCt
  set Cm := 4 * C₀ * c * (4 ^ 21 + 1) with hCm
  have hCt0 : 0 ≤ Ct := by positivity
  have hCm0 : 0 ≤ Cm := by positivity
  refine ⟨Ct + 1 + Cm, by positivity, ?_⟩
  intro Q T N k hQ hk hT hN hNA D hD hW
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hZ1, hQZ, hkZ, hTZ, hNZ⟩ := le_prod_facts hQ hk hT hN
  set Z := Q * k * T * N with hZ
  set A := Q ^ 2 * k * T with hA
  have hA1 : 1 ≤ A := by
    have := one_le_pow₀ (n := 2) hQ
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hk') hT
  have hAND : 0 ≤ A / N * D := by positivity
  have hS1 : 1 ≤ A + A / N * D := by linarith
  have hZε : 1 ≤ Z ^ ε := Real.one_le_rpow hZ1 hε.le
  have hCbig : ∀ x : ℝ, x ≤ Ct + 1 + Cm → x ≤ (Ct + 1 + Cm) * Z ^ ε * (A + A / N * D) := by
    intro x hx
    have h1 : (Ct + 1 + Cm) * 1 ≤ (Ct + 1 + Cm) * Z ^ ε :=
      mul_le_mul_of_nonneg_left hZε (by positivity)
    have h2 : (Ct + 1 + Cm) * Z ^ ε * 1 ≤ (Ct + 1 + Cm) * Z ^ ε * (A + A / N * D) :=
      mul_le_mul_of_nonneg_left hS1 (by positivity)
    linarith
  set V := Z ^ η with hV
  have hV1 : 1 ≤ V := Real.one_le_rpow hZ1 hη.le
  set Y₀ := N / (k * Q * T) with hY₀
  have hY₀0 : 0 ≤ Y₀ := by positivity
  have hY₀Q : Y₀ ≤ Q := by
    rw [hY₀, div_le_iff₀ (by positivity)]
    have : Q * (k * Q * T) = A := by rw [hA]; ring
    linarith
  by_cases htriv : (2 : ℝ) ^ 15 * V ^ 2 ≤ Z ^ ε
  swap
  · -- `QkTN` is bounded: the trivial bound
    have hlt : Z ^ (ε / 2) ≤ K := by
      have e : Z ^ (ε / 2) * V ^ 2 ≤ Z ^ ε := by
        rw [hV, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
          ← Real.rpow_add (by linarith)]
        exact rpow_mono_exp hZ1 (by push_cast; linarith)
      by_contra hc'
      push_neg at hc'
      have : K * V ^ 2 ≤ Z ^ (ε / 2) * V ^ 2 :=
        mul_le_mul_of_nonneg_right hc'.le (by positivity)
      exact htriv (by rw [← hK]; linarith)
    refine youngBound_mono (trivial_bound hQ hk hT hN) ?_
    exact hCbig _ ((trivial_case_le hQ hk hT hN hε hlt).trans (by linarith))
  have hWin1 : 1 ≤ Z ^ ε := hZε
  by_cases hbig : 256 * Y₀ * V ≤ Q / 4
  swap
  · -- `Y > Q/4`: `Q` lies in the window, and `Δ'(Q, k, T, N) ≤ D` bounds `Δ(Q, k, T, N)`
    push_neg at hbig
    have hQW : Q ≤ Y₀ * Z ^ ε := by
      have h1 : 1024 * V ≤ 2 ^ 15 * V ^ 2 := by nlinarith
      have h2 : Y₀ * (1024 * V) ≤ Y₀ * Z ^ ε :=
        mul_le_mul_of_nonneg_left (h1.trans htriv) hY₀0
      linarith
    have hDP := hW Q T N hY₀Q hQW le_rfl (le_mul_of_one_le_right (by linarith) hWin1) le_rfl
      (le_mul_of_one_le_right (by linarith) hWin1)
    have hY := hDP 1 Q T 1 k le_rfl hQ hT le_rfl hk (le_of_eq (by ring)) le_rfl
    rw [div_one, div_one] at hY
    refine youngBound_mono (youngBound_of_all hY) ?_
    have hAN : 1 ≤ A / N := by rw [le_div_iff₀ (by linarith)]; linarith
    have hDle : D ≤ A / N * D := le_mul_of_one_le_left hD hAN
    have h1 : D ≤ 1 * 1 * (A + A / N * D) := by linarith
    calc D ≤ 1 * 1 * (A + A / N * D) := h1
      _ ≤ (Ct + 1 + Cm) * Z ^ ε * (A + A / N * D) := by gcongr; linarith
  -- the main case: run the smooth bound at `T' = max T 4`, then shift back to `T`
  set T' := max T 4 with hT'
  have hTT' : T ≤ T' := le_max_left _ _
  have hT'2 : 2 ≤ T' := le_trans (by norm_num) (le_max_right T 4)
  have hT'4 : T' ≤ 4 * T := max_le (by linarith) (by linarith)
  have hQkN : 0 ≤ Q * k * N := by positivity
  set Z' := Q * k * T' * N with hZ'
  have hZZ' : Z' ≤ 4 * Z := by
    have e1 : Z' = Q * k * N * T' := by rw [hZ']; ring
    have e2 : 4 * Z = Q * k * N * (4 * T) := by rw [hZ]; ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left hT'4 hQkN
  have hZZ'1 : Z ≤ Z' := by
    have e1 : Z' = Q * k * N * T' := by rw [hZ']; ring
    have e2 : Z = Q * k * N * T := by rw [hZ]; ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left hTT' hQkN
  have hZ'1 : 1 ≤ Z' := hZ1.trans hZZ'1
  set V' := Z' ^ η with hV'
  have h4η : (4 : ℝ) ^ η ≤ 2 := by
    calc (4 : ℝ) ^ η ≤ 4 ^ (1 / 2 : ℝ) := rpow_mono_exp (by norm_num) hη1
      _ = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
  have hV'V : V' ≤ 2 * V := by
    calc V' ≤ (4 * Z) ^ η := Real.rpow_le_rpow (by linarith) hZZ' hη.le
      _ = 4 ^ η * V := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 * V := mul_le_mul_of_nonneg_right h4η (by linarith)
  have hV'1 : 1 ≤ V' := Real.one_le_rpow hZ'1 hη.le
  set Y₀' := N / (k * Q * T') with hY₀'
  have hY₀'0 : 0 ≤ Y₀' := by positivity
  have hY₀'Y : Y₀' ≤ Y₀ :=
    div_le_div_of_nonneg_left (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_left hTT' (by positivity))
  have hY₀T : Y₀' * T' = Y₀ * T := by
    rw [hY₀', hY₀]; field_simp
  have hNA' : N ≤ Q ^ 2 * k * T' :=
    hNA.trans (mul_le_mul_of_nonneg_left hTT' (by positivity))
  have hYQ' : 128 * Y₀' * V' ≤ Q / 4 := by
    have : 128 * Y₀' * V' ≤ 128 * Y₀ * (2 * V) :=
      mul_le_mul (by linarith) hV'V (by linarith) (by positivity)
    linarith
  -- the window gives `Δ'` at `R₀ = 2^15 Y₀ V²`
  set R₀ := 2 ^ 15 * Y₀ * V ^ 2 with hR₀
  have hR₀1 : Y₀ ≤ R₀ := by
    have : 1 ≤ (2 : ℝ) ^ 15 * V ^ 2 := by nlinarith
    rw [hR₀]; nlinarith
  have hR₀2 : R₀ ≤ Y₀ * Z ^ ε := by
    have : R₀ = Y₀ * (2 ^ 15 * V ^ 2) := by rw [hR₀]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left htriv hY₀0
  have hDP := hW R₀ T N hR₀1 hR₀2 le_rfl (le_mul_of_one_le_right (by linarith) hWin1) le_rfl
    (le_mul_of_one_le_right (by linarith) hWin1)
  have hKc : 2 ^ 27 * Y₀' ^ 2 * k * T' * V' ^ 3 ≤ R₀ ^ 2 * k * T := by
    have e1 : 2 ^ 27 * Y₀' ^ 2 * k * T' * V' ^ 3 = 2 ^ 27 * (Y₀' * (Y₀' * T') * k) * V' ^ 3 := by
      ring
    have e2 : R₀ ^ 2 * k * T = 2 ^ 27 * (Y₀ * (Y₀ * T) * k) * (8 * V ^ 4) := by
      rw [hR₀]; ring
    rw [e1, e2, hY₀T]
    have h1 : Y₀' * (Y₀ * T) * k ≤ Y₀ * (Y₀ * T) * k := by gcongr
    have h2 : V' ^ 3 ≤ 8 * V ^ 4 := by
      have : V' ^ 3 ≤ (2 * V) ^ 3 := pow_le_pow_left₀ (by linarith) hV'V 3
      have h3 : V ^ 3 ≤ V ^ 4 := pow_le_pow_right₀ hV1 (by norm_num)
      nlinarith
    gcongr
  have hΔ : ∀ (X R U C : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ C → 1 ≤ ℓ →
      X * R ^ 2 * ℓ * U ≤ 2 ^ 27 * Y₀' ^ 2 * k * T' * V' ^ 3 →
      X ≤ C → YoungBound allΘ R ℓ U (N / C) (D / X) :=
    fun X R U C ℓ hX hR hU hC hℓ hB hXC ↦ hDP X R U C ℓ hX hR hU hC hℓ (hB.trans hKc) hXC
  have hsm := hcore Q T' N k D hQ hk hT'2 hN hNA' hD hYQ' hΔ
  set L2 := ((Nat.log 2 ⌊N⌋₊ + 1 : ℕ) : ℝ) ^ 2 with hL2
  set A' := Q ^ 2 * k * T' with hA'
  have hY2 := youngBound_prim_of_two hk (youngBound2_of_smooth w hk (by linarith) hsm)
  have hY := youngBound_shift_T_up (by linarith) hTT' (by positivity) hY2
  refine youngBound_mono hY ?_
  -- the arithmetic
  have hL2le : L2 ≤ c * V ^ 2 := by
    have h1 := natLog_floor_le hN hη
    have h2 : N ^ η ≤ V := Real.rpow_le_rpow (by linarith) hNZ hη.le
    have h3 : ((Nat.log 2 ⌊N⌋₊ + 1 : ℕ) : ℝ) ≤ (2 / η + 1) * V :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc L2 ≤ ((2 / η + 1) * V) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      _ = c * V ^ 2 := by rw [hc]; ring
  have hP' : Z' ^ (40 * η) ≤ 4 ^ 20 * Z ^ (40 * η) := by
    calc Z' ^ (40 * η) ≤ (4 * Z) ^ (40 * η) := Real.rpow_le_rpow (by linarith) hZZ' (by positivity)
      _ = 4 ^ (40 * η) * Z ^ (40 * η) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 4 ^ ((20 : ℕ) : ℝ) * Z ^ (40 * η) := by
          gcongr
          · norm_num
          · push_cast; linarith
      _ = 4 ^ 20 * Z ^ (40 * η) := by rw [Real.rpow_natCast]
  have hRle : Z' ^ 41 / V' ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc Z' ^ 41 = Z' ^ ((41 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ Z' ^ ((n : ℝ) * η) := rpow_mono_exp hZ'1 (by push_cast; linarith)
      _ = V' ^ n := by rw [hV', ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm]
  have hEP : V ^ 2 * Z ^ (40 * η) ≤ Z ^ ε := by
    rw [hV, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
    exact rpow_mono_exp hZ1 (by push_cast; linarith)
  have hA'le : A' ≤ 4 * A := by
    have : 4 * A = Q ^ 2 * k * (4 * T) := by rw [hA]; ring
    rw [this, hA']; exact mul_le_mul_of_nonneg_left hT'4 (by positivity)
  have hfin := main_final_arith (P := Z ^ (40 * η)) (F := Z ^ ε) (N := N) (D := D) hC₀
    (by positivity : (0 : ℝ) ≤ c) hL2le hP' (by positivity)
    (Real.one_le_rpow hZ1 (by positivity)) hRle (by positivity) hEP hA'le (by positivity) hA1
    (by linarith) hD (by positivity)
  refine hfin.trans ?_
  rw [← hCm]
  gcongr
  linarith

/-! ### The bootstrap with `Theorem16''` -/

/-- The main case of Proposition 2.6 (`h1_caseI`) from `Theorem16''`. -/
theorem h1_caseI'' (T16 : Theorem16'' Θ) {e : ℝ} (he1 : 1 ≤ e) (he2 : e ≤ 2) (h : H2 allΘ e) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q T N : ℝ) (k : ℕ), 1 ≤ Q → 1 ≤ k → 1 ≤ T → 1 ≤ N →
      N ^ 2 ≤ Q ^ 2 * k * T * N ^ (1 / e) →
        YoungBound Θ Q k T N (C * (Q * k * T * N) ^ ε * (Q ^ 2 * k * T)) := by
  intro ε hε
  set η := min (ε / 27) (1 / 30) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη27 : 27 * η ≤ ε := by have := min_le_left (ε / 27) (1 / 30); linarith
  have hη30 : 30 * η ≤ 1 := by have := min_le_right (ε / 27) (1 / 30); linarith
  obtain ⟨C16, hC16, hT16⟩ := T16 η hη
  obtain ⟨C2, hC2, hDP⟩ := deltaPrime_of_h2 he1 h hη
  refine ⟨C16 * (1 + 2 * C2), by positivity, fun Q T N k hQ hk hT hN hcase ↦ ?_⟩
  obtain ⟨hX1, hQX, hkX, hTX, hNX⟩ := le_prod_facts hQ hk hT hN
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set A := Q ^ 2 * k * T with hAdef
  set X := Q * k * T * N with hXdef
  have hA : 1 ≤ A := by
    have := one_le_pow₀ (n := 2) hQ
    have := one_le_mul_of_one_le_of_one_le this hk'
    exact one_le_mul_of_one_le_of_one_le this hT
  have he0 : 0 < e := by linarith
  have hNe : N ^ (1 / e) ≤ N := by
    calc N ^ (1 / e) ≤ N ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN (by rw [div_le_one he0]; exact he1)
      _ = N := Real.rpow_one N
  have hNA : N ≤ A := by nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ N by linarith) (1 / e)]
  -- the hypothesis of Theorem 1.6
  have hcond : N ≤ A := hNA
  set Qs := N / (k * Q * T) with hQs
  have hQs0 : 0 ≤ Qs := by positivity
  set V := X ^ η with hV
  have hV1 : 1 ≤ V := Real.one_le_rpow hX1 hη.le
  obtain ⟨W, hW⟩ : ∃ W, W = V := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hQsA : Qs ^ 2 * k * T = N ^ 2 / A := by
    rw [hQs, hAdef]; field_simp
  have hWV : W ≤ V ^ 3 := by rw [hW]; exact le_self_pow₀ hV1 (by norm_num)
  set B := Qs ^ 2 * k * T * W ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  have hBeq : B = N ^ 2 / A * W ^ 3 := by rw [hB, hQsA]
  set Dw := C2 * (B ^ 3 * (N * W)) ^ η * (B ^ e + N * W) with hDw
  -- the window bound
  have hbar : DeltaPrimeWin W Qs k T N Dw := by
    intro R U M hR1 hR2 hU1 hU2 hM1 hM2
    refine deltaPrimeBound_mono (hDP R U M k (by linarith)) ?_
    have hRk : R ^ 2 * k * U ≤ B := by
      have hR : R ^ 2 ≤ (Qs * W) ^ 2 := pow_le_pow_left₀ (by linarith) hR2 2
      calc R ^ 2 * k * U ≤ (Qs * W) ^ 2 * k * (T * W) := by gcongr; linarith
        _ = B := by rw [hB]; ring
    have hRk0 : 0 ≤ R ^ 2 * k * U := by
      have : 0 ≤ U := by linarith
      positivity
    have hM0 : 0 ≤ M := by linarith
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (mul_le_mul (pow_le_pow_left₀ hRk0 hRk 3) hM2 hM0 (by positivity)) hη.le) hC2)
      (add_le_add (Real.rpow_le_rpow hRk0 hRk (by linarith)) hM2) (by positivity)
      (by positivity)
  have hY := hT16 Q T N k hQ hk hT hN hcond Dw (by positivity) (by rw [hW] at hbar; exact hbar)
  refine youngBound_mono hY ?_
  -- the arithmetic
  have hN2A : N ^ 2 / A ≤ N ^ (1 / e) := by
    rw [div_le_iff₀ (by linarith)]; linarith [mul_comm A (N ^ (1 / e))]
  have hBe : B ^ e ≤ N * V ^ 18 := by
    rw [hBeq, Real.mul_rpow (by positivity) (by positivity)]
    have h1 : (N ^ 2 / A) ^ e ≤ N := by
      calc (N ^ 2 / A) ^ e ≤ (N ^ (1 / e)) ^ e :=
            Real.rpow_le_rpow (by positivity) hN2A (by linarith)
        _ = N := rpow_inv_rpow' (by linarith) he0
    have h2 : (W ^ 3) ^ e ≤ (V ^ 9) ^ 2 :=
      rpow_le_sq_of_le (by positivity) (by
        calc W ^ 3 ≤ (V ^ 3) ^ 3 := pow_le_pow_left₀ hW0 hWV 3
          _ = V ^ 9 := by ring) (one_le_pow₀ hV1) (by linarith) he2
    calc (N ^ 2 / A) ^ e * (W ^ 3) ^ e ≤ N * (V ^ 9) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by linarith)
      _ = N * V ^ 18 := by ring
  have hBle : B ≤ N ^ 2 * V ^ 9 := by
    rw [hBeq]
    have h1 : N ^ 2 / A ≤ N ^ 2 := div_le_self (by positivity) hA
    calc N ^ 2 / A * W ^ 3 ≤ N ^ 2 * (V ^ 3) ^ 3 :=
          mul_le_mul h1 (pow_le_pow_left₀ hW0 hWV 3) (by positivity) (by positivity)
      _ = N ^ 2 * V ^ 9 := by ring
  have hpowη : (B ^ 3 * (N * W)) ^ η ≤ V ^ 8 := by
    have h1 : B ^ 3 * (N * W) ≤ X ^ 7 * V ^ 30 := by
      calc B ^ 3 * (N * W) ≤ (N ^ 2 * V ^ 9) ^ 3 * (N * V ^ 3) :=
            mul_le_mul (pow_le_pow_left₀ hB0 hBle 3) (mul_le_mul_of_nonneg_left hWV
              (by linarith)) (by positivity) (by positivity)
        _ = N ^ 7 * V ^ 30 := by ring
        _ ≤ X ^ 7 * V ^ 30 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by linarith) hNX 7) (by positivity)
    calc (B ^ 3 * (N * W)) ^ η ≤ (X ^ 7 * V ^ 30) ^ η :=
          Real.rpow_le_rpow (by positivity) h1 hη.le
      _ = (X ^ 7) ^ η * (V ^ 30) ^ η := Real.mul_rpow (by positivity) (by positivity)
      _ = V ^ 7 * (V ^ 30) ^ η := by rw [pow_rpow_comm' (by linarith)]
      _ ≤ V ^ 7 * V := mul_le_mul_of_nonneg_left
          (pow_rpow_le_self hV1 hη.le (by push_cast; linarith)) (by positivity)
      _ = V ^ 8 := by ring
  have hNW : N * W ≤ N * V ^ 18 := by
    refine mul_le_mul_of_nonneg_left (hWV.trans ?_) (by linarith)
    exact pow_le_pow_right₀ hV1 (by norm_num)
  have hDw : A / N * Dw ≤ 2 * C2 * V ^ 26 * A := by
    have hAN : 0 ≤ A / N := by positivity
    have h1 : A / N * (B ^ e + N * W) ≤ 2 * A * V ^ 18 := by
      have := add_le_add hBe hNW
      calc A / N * (B ^ e + N * W) ≤ A / N * (N * V ^ 18 + N * V ^ 18) :=
            mul_le_mul_of_nonneg_left this hAN
        _ = 2 * A * V ^ 18 := by field_simp; ring
    calc A / N * Dw = C2 * (B ^ 3 * (N * W)) ^ η * (A / N * (B ^ e + N * W)) := by
          rw [hDw]; ring
      _ ≤ C2 * V ^ 8 * (2 * A * V ^ 18) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpowη hC2) h1 (by positivity) (by positivity)
      _ = 2 * C2 * V ^ 26 * A := by ring
  have hV27 : V ^ 27 ≤ X ^ ε := by
    rw [hV, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by push_cast; linarith)
  have hV26 : V * V ^ 26 = V ^ 27 := by ring
  calc C16 * X ^ η * (A + A / N * Dw) ≤ C16 * V * (A + 2 * C2 * V ^ 26 * A) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ C16 * V * (V ^ 26 * A + 2 * C2 * V ^ 26 * A) := by
        gcongr
        exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ hV1)
    _ = C16 * (1 + 2 * C2) * V ^ 27 * A := by ring
    _ ≤ C16 * (1 + 2 * C2) * X ^ ε * A := by gcongr

/-- **Young's Proposition 2.6** from `Theorem16''`. -/
theorem h1_of_h2'' (T16 : Theorem16'' Θ) {e : ℝ} (he1 : 1 ≤ e) (he2 : e ≤ 2) (h : H2 allΘ e) :
    H1 Θ (2 - 1 / e) :=
  h1_of_caseI he1 he2 (h1_caseI'' T16 he1 he2 h)

/-- The bootstrap for a sub-family `Θ` (`theorem11_of_theta`), with `Theorem16''`. -/
theorem theorem11_of_theta'' (T15 : Theorem15' Θ) (T16 : Theorem16'' Θ)
    (tr1 : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → H1 Θ e → H1 allΘ e)
    (tr2 : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → H2 Θ e → H2 allΘ e) : Theorem11 := by
  have hr : ∀ e : ℝ, 1 ≤ e → e ≤ 2 → 1 ≤ 2 - 1 / e ∧ 2 - 1 / e ≤ 2 := fun e he1 _ ↦ by
    have h0 : 0 < 1 / e := by positivity
    have h1 : 1 / e ≤ 1 := by rw [div_le_one (by linarith)]; exact he1
    constructor <;> linarith
  exact theorem11_of_props
    (fun e he1 he2 h ↦ tr2 _ (hr e he1 he2).1 (hr e he1 he2).2 (h2_of_h1 T15 he1 he2 h))
    (fun e he1 he2 h ↦ tr1 _ (hr e he1 he2).1 (hr e he1 he2).2 (h1_of_h2'' T16 he1 he2 h))

/-- Theorem 1.1 from Theorems 1.5 and 1.6 for primitive `θ`. -/
theorem theorem11_of_prim'' (T15 : Theorem15' primΘ) (T16 : Theorem16'' primΘ) : Theorem11 :=
  theorem11_of_theta'' T15 T16 (fun _ he1 _ h ↦ h1_all_of_prim he1 h)
    (fun _ he1 _ h ↦ h2_all_of_prim he1 h)

/-- **Young's Theorem 1.1 from Theorem 1.5 alone**: Theorem 1.6 is `theorem16''_prim`. -/
theorem theorem11_of_theorem15' (T15 : Theorem15' primΘ) : Theorem11 :=
  theorem11_of_prim'' T15 theorem16''_prim

end Young.Hybrid
