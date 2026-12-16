/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Thm16Box

/-!
# Theorem 1.6: the smooth sum, with the parameters chosen

With `V = Z^η`, `Λ = V/T`, `M = ⌊N⌋²⌈8V⌉`, `J = ⌈log₂ M⌉`, `B = ⌊2Q⌋ + 16M` and, in the box
`[N₁, 2N₁) × [N₂, 2N₂)`, `J₀(g) = ⌈log₂ ⌈4N₁N₂Λ/g⌉⌉`, the box bound applies to every box.
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid

theorem smoothSum_zero (w : YWeight) (Q : ℝ) (k : ℕ) (T N : ℝ) :
    smoothSum w Q k T N (fun _ ↦ 0) = 0 := by
  unfold smoothSum smoothG
  simp

/-- The dyadic exponent `J₀(g)` of a box. -/
noncomputable def jBox (x : ℝ) (g : ℕ) : ℕ := Nat.clog 2 ⌈x / g⌉₊

theorem jBox_le {x : ℝ} {M : ℕ} (hx : x ≤ M) (g : ℕ) : jBox x g ≤ Nat.clog 2 M := by
  unfold jBox
  refine Nat.clog_mono_right 2 (Nat.ceil_le.2 ?_)
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp
  · have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    rcases le_or_gt x 0 with h0 | h0
    · exact (div_nonpos_of_nonpos_of_nonneg h0 (by positivity)).trans (by positivity)
    · exact (div_le_self h0.le hg1).trans hx

theorem jBox_cover {x : ℝ} {g : ℕ} (hg : 1 ≤ g) : x ≤ 2 ^ (jBox x g) * g := by
  unfold jBox
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have h1 : x / g ≤ ⌈x / g⌉₊ := Nat.le_ceil _
  have h2 : (⌈x / g⌉₊ : ℝ) ≤ ((2 ^ Nat.clog 2 ⌈x / g⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) _
  push_cast at h2
  rw [div_le_iff₀ hg0] at h1
  nlinarith

theorem jBox_cut {x : ℝ} {g : ℕ} (hg : 1 ≤ g) (hx : (g : ℝ) < x) :
    (2 : ℝ) ^ (jBox x g) < 4 * (x / g) := by
  unfold jBox
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hxg : 1 < x / g := by rw [lt_div_iff₀ hg0]; linarith
  have hc1 : 1 ≤ ⌈x / g⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have h1 := pow_clog_le_two_mul hc1
  have h1' : (2 : ℝ) ^ Nat.clog 2 ⌈x / g⌉₊ ≤ 2 * (⌈x / g⌉₊ : ℝ) := by exact_mod_cast h1
  have h2 : (⌈x / g⌉₊ : ℝ) < x / g + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

/-- The size facts for `M = ⌊N⌋²⌈8V⌉`. -/
theorem M_facts {Q T N V Z η : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T) (hN : 1 ≤ N)
    (hZ : Z = Q * k * T * N) (hV : V = Z ^ η) (hη : 0 < η) (hη1 : η ≤ 1) :
    1 ≤ ⌊N⌋₊ * ⌊N⌋₊ * ⌈8 * V⌉₊ ∧ ⌊N⌋₊ * ⌊N⌋₊ ≤ ⌊N⌋₊ * ⌊N⌋₊ * ⌈8 * V⌉₊ ∧
      ((⌊N⌋₊ * ⌊N⌋₊ * ⌈8 * V⌉₊ : ℕ) : ℝ) ≤ 9 * Z ^ 3 ∧
      4 * N * V ≤ ((⌊N⌋₊ * ⌊N⌋₊ * ⌈8 * V⌉₊ : ℕ) : ℝ) := by
  obtain ⟨hZ1, hQZ, hkZ, hTZ, hNZ⟩ := le_prod_facts hQ hk hT hN
  rw [← hZ] at hZ1 hQZ hkZ hTZ hNZ
  have hV1 : 1 ≤ V := by rw [hV]; exact Real.one_le_rpow hZ1 hη.le
  have hVZ : V ≤ Z := by rw [hV]; exact Real.rpow_le_self_of_one_le hZ1 hη1
  have hf1 : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by simpa using hN)
  have hc1 : 1 ≤ ⌈8 * V⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have hfl : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le (by linarith)
  have hfl1 : (1 : ℝ) ≤ ⌊N⌋₊ := by exact_mod_cast hf1
  have hN2 : N ≤ 2 * ⌊N⌋₊ := by
    have := Nat.lt_floor_add_one N
    linarith
  refine ⟨Nat.mul_le_mul (Nat.mul_le_mul hf1 hf1) hc1, Nat.le_mul_of_pos_right _ hc1, ?_, ?_⟩
  · push_cast
    have hc : (⌈8 * V⌉₊ : ℝ) ≤ 9 * Z := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 8 * V)
      linarith
    calc (⌊N⌋₊ : ℝ) * ⌊N⌋₊ * ⌈8 * V⌉₊ ≤ Z * Z * (9 * Z) := by
          gcongr <;> linarith
      _ = 9 * Z ^ 3 := by ring
  · push_cast
    have hc : 8 * V ≤ (⌈8 * V⌉₊ : ℝ) := Nat.le_ceil _
    calc 4 * N * V ≤ 4 * (2 * ⌊N⌋₊) * V := by gcongr
      _ = ⌊N⌋₊ * (8 * V) := by ring
      _ ≤ ⌊N⌋₊ * ⌊N⌋₊ * (8 * V) := by
          gcongr; nlinarith
      _ ≤ ⌊N⌋₊ * ⌊N⌋₊ * ⌈8 * V⌉₊ := by gcongr

set_option maxHeartbeats 1600000 in
open scoped Classical in
/-- **Theorem 1.6, the core case** (`T ≥ 2`, `Y ≤ Q/4`): the smooth sum is
`≪ (log N)² (Z^{40η} (Q²kT + (Q²kT/N) D) + Z^{41}/Vⁿ) ‖α‖²`. -/
theorem exists_smooth_core (w : YWeight) (Bw : ℝ) (hB : ∀ x, w.w x ≤ Bw) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1 / 2) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q T N : ℝ) (k : ℕ) (D : ℝ), 1 ≤ Q → 1 ≤ k → 2 ≤ T → 1 ≤ N →
      N ≤ Q ^ 2 * k * T → 0 ≤ D →
      128 * (N / (k * Q * T)) * (Q * k * T * N) ^ η ≤ Q / 4 →
      (∀ (X R U C : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ C → 1 ≤ ℓ →
        X * R ^ 2 * ℓ * U ≤ 2 ^ 27 * (N / (k * Q * T)) ^ 2 * k * T * ((Q * k * T * N) ^ η) ^ 3 →
        X ≤ C → YoungBound allΘ R ℓ U (N / C) (D / X)) →
      ∀ α : ℕ × ℕ → ℂ, smoothSum w Q k T N α ≤
        C * ((Nat.log 2 ⌊N⌋₊ + 1 : ℕ) : ℝ) ^ 2 *
          ((Q * k * T * N) ^ (40 * η) * (Q ^ 2 * k * T + Q ^ 2 * k * T / N * D) +
            (Q * k * T * N) ^ 41 / ((Q * k * T * N) ^ η) ^ n) * ∑ x ∈ pairs N, ‖α x‖ ^ 2 := by
  obtain ⟨C, hC, hbox⟩ := exists_box_le w Bw hB hη hη1 n
  refine ⟨C, hC, ?_⟩
  intro Q T N k D hQ hk hT hN hNA hD hYQ hΔ α
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hZ1, hQZ, hkZ, hTZ, hNZ⟩ := le_prod_facts hQ hk hT1 hN
  set Z := Q * k * T * N with hZ
  set V := Z ^ η with hV
  have hV1 : 1 ≤ V := Real.one_le_rpow hZ1 hη.le
  set Y := 128 * (N / (k * Q * T)) * V with hY
  set Lam := V / T with hLam
  set M := ⌊N⌋₊ * ⌊N⌋₊ * ⌈8 * V⌉₊ with hM
  set J := Nat.clog 2 M with hJ
  set B := ⌊2 * Q⌋₊ + 16 * M with hBdef
  obtain ⟨hM1, hNM, hMZ, hNVM⟩ := M_facts hQ hk hT1 hN hZ hV hη (by linarith)
  set Tot := Z ^ (40 * η) * (Q ^ 2 * k * T + Q ^ 2 * k * T / N * D) + Z ^ 41 / V ^ n with hTot
  have hTot0 : 0 ≤ Tot := by positivity
  set Kc := 2 ^ 27 * (N / (k * Q * T)) ^ 2 * k * T * V ^ 3 with hKc
  -- the parameter facts
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hkQ1 : (1 : ℝ) ≤ k * Q := one_le_mul_of_one_le_of_one_le hk' hQ
  have h2J : (2 : ℝ) ^ J ≤ 2 * M := by
    have := pow_clog_le_two_mul hM1
    rw [← hJ] at this
    exact_mod_cast this
  have hBQ : ⌊2 * Q⌋₊ ≤ B := Nat.le_add_right _ _
  have hBN : ⌊N⌋₊ * ⌊N⌋₊ ≤ B := by rw [hBdef]; omega
  have hB1 : 1 ≤ B := by rw [hBdef]; omega
  have hBZ : (B : ℝ) ≤ 146 * Z ^ 3 := by
    rw [hBdef]; push_cast
    have h1 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
    have h2 : Q ≤ Z ^ 3 := hQZ.trans (le_self_pow₀ hZ1 (by norm_num))
    linarith
  have hB4 : 4 * 2 ^ (J + 1) / (k * Q) ≤ (B : ℝ) := by
    rw [div_le_iff₀ (by linarith), hBdef]; push_cast
    have : (0 : ℝ) ≤ ⌊2 * Q⌋₊ := by positivity
    rw [pow_succ]
    have h1 : (2 : ℝ) ^ J * 2 * 4 ≤ 16 * M := by linarith
    have h2 : 16 * (M : ℝ) ≤ 16 * M * (k * Q) := le_mul_of_one_le_right (by positivity) hkQ1
    have h3 : (0 : ℝ) ≤ ⌊2 * Q⌋₊ * (k * Q) := by positivity
    rw [add_mul]
    linarith
  have hB4' : 4 * ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) / (k * Q) ≤ B := by
    rw [div_le_iff₀ (by linarith), hBdef]; push_cast
    have : (0 : ℝ) ≤ ⌊2 * Q⌋₊ := by positivity
    have h : ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) ≤ M := by exact_mod_cast hNM
    push_cast at h
    have h2 : 16 * (M : ℝ) ≤ 16 * M * (k * Q) := le_mul_of_one_le_right (by positivity) hkQ1
    have h3 : (0 : ℝ) ≤ ⌊2 * Q⌋₊ * (k * Q) := by positivity
    rw [add_mul]
    linarith
  have hJN : ⌊N⌋₊ * ⌊N⌋₊ ≤ 2 ^ J := hNM.trans (Nat.le_pow_clog (by norm_num) _)
  have hKcO : ∀ N₁ N₂ : ℝ, 0 < N₁ → 0 < N₂ → N ≤ 8 * (N₁ * N₂) →
      4 * Y ^ 2 * k * T * (T * k * Q * Y / (N₁ * N₂) + 7) ≤ Kc := by
    intro N₁ N₂ hN₁ hN₂ hN8
    have hTY : T * k * Q * Y = 128 * N * V := by rw [hY]; field_simp
    have h1 : T * k * Q * Y / (N₁ * N₂) ≤ 1024 * V := by
      rw [hTY, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hN8 (by positivity : (0 : ℝ) ≤ 128 * V)
      linarith
    have hY2 : Y ^ 2 = 128 ^ 2 * (N / (k * Q * T)) ^ 2 * V ^ 2 := by rw [hY]; ring
    have hW : 0 ≤ (N / (k * Q * T)) ^ 2 * k * T := by positivity
    calc 4 * Y ^ 2 * k * T * (T * k * Q * Y / (N₁ * N₂) + 7)
        ≤ 4 * Y ^ 2 * k * T * (1024 * V + 7 * V) := by gcongr; linarith
      _ = 4 * 128 ^ 2 * 1031 * ((N / (k * Q * T)) ^ 2 * k * T) * V ^ 3 := by rw [hY2]; ring
      _ ≤ 2 ^ 27 * ((N / (k * Q * T)) ^ 2 * k * T) * V ^ 3 := by gcongr; norm_num
      _ = Kc := by rw [hKc]; ring
  have hKcD : 8 * Y ^ 2 * k * T ≤ Kc := by
    have hY2 : Y ^ 2 = 128 ^ 2 * (N / (k * Q * T)) ^ 2 * V ^ 2 := by rw [hY]; ring
    have hW : 0 ≤ (N / (k * Q * T)) ^ 2 * k * T := by positivity
    have hV23 : V ^ 2 ≤ V ^ 3 := pow_le_pow_right₀ hV1 (by norm_num)
    calc 8 * Y ^ 2 * k * T = 8 * 128 ^ 2 * ((N / (k * Q * T)) ^ 2 * k * T) * V ^ 2 := by
          rw [hY2]; ring
      _ ≤ 2 ^ 27 * ((N / (k * Q * T)) ^ 2 * k * T) * V ^ 3 := by gcongr; norm_num
      _ = Kc := by rw [hKc]; ring
  have hKcS : 32768 * N ^ 2 * (1024 * T * Lam ^ 2 + 1400 * Lam) / (k * Q ^ 2) ≤ Kc := by
    have hW : 0 ≤ (N / (k * Q * T)) ^ 2 * k * T := by positivity
    have e : 32768 * N ^ 2 * (1024 * T * Lam ^ 2 + 1400 * Lam) / (k * Q ^ 2) =
        32768 * ((N / (k * Q * T)) ^ 2 * k * T) * (1024 * V ^ 2 + 1400 * V) := by
      rw [hLam]; field_simp
    rw [e]
    have hV2 : V ^ 2 ≤ V ^ 3 := pow_le_pow_right₀ hV1 (by norm_num)
    have hV13 : V ≤ V ^ 3 := le_self_pow₀ hV1 (by norm_num)
    calc 32768 * ((N / (k * Q * T)) ^ 2 * k * T) * (1024 * V ^ 2 + 1400 * V)
        ≤ 32768 * ((N / (k * Q * T)) ^ 2 * k * T) * (1024 * V ^ 3 + 1400 * V ^ 3) := by gcongr
      _ ≤ 2 ^ 27 * ((N / (k * Q * T)) ^ 2 * k * T) * V ^ 3 := by
          rw [show (1024 * V ^ 3 + 1400 * V ^ 3) = 2424 * V ^ 3 by ring]
          have : 0 ≤ ((N / (k * Q * T)) ^ 2 * k * T) * V ^ 3 := by positivity
          have h := mul_le_mul_of_nonneg_right (show (32768 : ℝ) * 2424 ≤ 2 ^ 27 by norm_num) this
          linarith
      _ = Kc := by rw [hKc]; ring
  -- the boxes
  have hboxes := smoothSum_le_boxes w (by linarith : (0 : ℝ) < T) α (Q := Q) (k := k) (N := N)
  have hper : ∀ a b : ℕ, smoothSum w Q k T N (boxCut a b α) ≤
      C * Tot * ∑ p ∈ pairs N, ‖boxCut a b α p‖ ^ 2 := by
    intro a b
    set αb : ℕ × ℕ → ℂ := fun p ↦
      if p ∈ pairs N ∧ Nat.Coprime (p.1 * p.2) k then boxCut a b α p else 0 with hαb
    have hcong : smoothSum w Q k T N (boxCut a b α) = smoothSum w Q k T N αb :=
      smoothSum_congr w Q k T N fun p hp hc ↦ by simp [hαb, hp, hc]
    have hnorm : ∑ p ∈ pairs N, ‖αb p‖ ^ 2 ≤ ∑ p ∈ pairs N, ‖boxCut a b α p‖ ^ 2 := by
      refine sum_le_sum fun p _ ↦ ?_
      simp only [hαb]
      split_ifs
      · exact le_rfl
      · simp
    rw [hcong]
    by_cases hne : ∃ p ∈ pairs N, αb p ≠ 0
    · obtain ⟨p, hp, hp0⟩ := hne
      have hp' : boxCut a b α p ≠ 0 := by
        intro h; apply hp0; simp [hαb, h]
      have hbx : 2 ^ a ≤ p.1 ∧ p.1 < 2 ^ (a + 1) ∧ 2 ^ b ≤ p.2 ∧ p.2 < 2 ^ (b + 1) := by
        by_contra h; apply hp'; simp [boxCut, h]
      obtain ⟨-, -, -, hlo, hhi⟩ := mem_pairs_iff.1 hp
      set N₁ : ℝ := 2 ^ a
      set N₂ : ℝ := 2 ^ b
      have hN₁ : 0 < N₁ := by positivity
      have hN₂ : 0 < N₂ := by positivity
      have hp1 : N₁ ≤ p.1 := by simp only [N₁]; exact_mod_cast hbx.1
      have hp1' : (p.1 : ℝ) < 2 * N₁ := by
        simp only [N₁]; rw [← pow_succ']; exact_mod_cast hbx.2.1
      have hp2 : N₂ ≤ p.2 := by simp only [N₂]; exact_mod_cast hbx.2.2.1
      have hp2' : (p.2 : ℝ) < 2 * N₂ := by
        simp only [N₂]; rw [← pow_succ']; exact_mod_cast hbx.2.2.2
      push_cast at hlo hhi
      have hNN : N₁ * N₂ ≤ N := (mul_le_mul hp1 hp2 hN₂.le (by positivity)).trans hhi
      have hN8 : N ≤ 8 * (N₁ * N₂) := by
        have : (p.1 : ℝ) * p.2 < (2 * N₁) * (2 * N₂) :=
          mul_lt_mul'' hp1' hp2' (by positivity) (by positivity)
        linarith
      have hbs : BoxSupp αb N₁ N₂ := by
        intro u hu
        have hu' : boxCut a b α u ≠ 0 := by
          intro h; apply hu; simp [hαb, h]
        have hbu : 2 ^ a ≤ u.1 ∧ u.1 < 2 ^ (a + 1) ∧ 2 ^ b ≤ u.2 ∧ u.2 < 2 ^ (b + 1) := by
          by_contra h; apply hu'; simp [boxCut, h]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [N₁]; exact_mod_cast hbu.1
        · simp only [N₁]; rw [← pow_succ']; exact_mod_cast hbu.2.1
        · simp only [N₂]; exact_mod_cast hbu.2.2.1
        · simp only [N₂]; rw [← pow_succ']; exact_mod_cast hbu.2.2.2
      have hαc : ∀ x, ¬ Nat.Coprime (x.1 * x.2) k → αb x = 0 := fun x hx ↦ by
        simp [hαb, hx]
      set x := 4 * N₁ * N₂ * Lam with hx
      have hxM : x ≤ M := by
        have : x ≤ 4 * N * V := by
          rw [hx, hLam]
          have : 4 * N₁ * N₂ * (V / T) = 4 * (N₁ * N₂) * V / T := by ring
          rw [this, div_le_iff₀ (by linarith)]
          have h1 : 4 * (N₁ * N₂) * V ≤ 4 * N * V := by gcongr
          have h2 : 4 * N * V ≤ 4 * N * V * T := le_mul_of_one_le_right (by positivity) hT1
          linarith
        exact this.trans hNVM
      have hJ0J : ∀ g, jBox x g ≤ J := fun g ↦ jBox_le hxM g
      have hJ0a : ∀ g, 1 ≤ g → 4 * N₁ * N₂ * Lam ≤ 2 ^ (jBox x g) * g := fun g hg ↦ jBox_cover hg
      have hYc : ∀ g : ℕ, 1 ≤ g → (g : ℝ) < 4 * N₁ * N₂ * Lam →
          4 * 2 ^ (jBox x g + 1) / (k * Q) ≤ Y / g := by
        intro g hg hgx
        have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
        have h1 := jBox_cut hg hgx
        have h2 : x ≤ 4 * N * V / T := by
          rw [hx, hLam]
          have : 4 * N₁ * N₂ * (V / T) = 4 * (N₁ * N₂) * V / T := by ring
          rw [this]
          gcongr
        rw [div_le_div_iff₀ (by linarith) hg0, pow_succ]
        have h3 : 4 * (2 ^ jBox x g * 2) * g ≤ 32 * x := by
          rw [← hx] at h1
          have := mul_lt_mul_of_pos_right h1 hg0
          have e : 4 * (x / g) * g = 4 * x := by field_simp
          rw [e] at this
          linarith
        have h4 : 32 * x ≤ Y * (k * Q) := by
          have e : Y * (k * Q) = 128 * N * V / T := by rw [hY]; field_simp
          rw [e]
          have : 32 * x ≤ 32 * (4 * N * V / T) := by linarith
          linarith [show 32 * (4 * N * V / T) = 128 * N * V / T by ring]
        linarith
      have h := hbox Q T N Y V Lam k B J M (jBox x) αb N₁ N₂ D Kc hQ hk hT hN hNA hN₁ hN₂ hN8 hNN
        hbs hαc rfl rfl hYQ rfl hJ0J hJ0a hYc hBQ hBN hB1 hBZ hB4 hB4' hJN rfl hM1 hMZ hD
        (hKcO N₁ N₂ hN₁ hN₂ hN8) hKcD hKcS hΔ
      refine h.trans ?_
      gcongr
    · push_neg at hne
      rw [smoothSum_congr w Q k T N (α' := fun _ ↦ 0) fun p hp _ ↦ hne p hp, smoothSum_zero]
      positivity
  refine hboxes.trans ?_
  calc ((Nat.log 2 ⌊N⌋₊ + 1 : ℕ) : ℝ) ^ 2 *
        ∑ a ∈ range (Nat.log 2 ⌊N⌋₊ + 1), ∑ b ∈ range (Nat.log 2 ⌊N⌋₊ + 1),
          smoothSum w Q k T N (boxCut a b α)
      ≤ ((Nat.log 2 ⌊N⌋₊ + 1 : ℕ) : ℝ) ^ 2 *
        ∑ a ∈ range (Nat.log 2 ⌊N⌋₊ + 1), ∑ b ∈ range (Nat.log 2 ⌊N⌋₊ + 1),
          C * Tot * ∑ p ∈ pairs N, ‖boxCut a b α p‖ ^ 2 := by
        gcongr with a _ b _
        exact hper a b
    _ = C * ((Nat.log 2 ⌊N⌋₊ + 1 : ℕ) : ℝ) ^ 2 * Tot * ∑ x ∈ pairs N, ‖α x‖ ^ 2 := by
        simp_rw [← mul_sum]
        rw [sum_norm_boxCut_sq]
        ring

end Young.Hybrid
