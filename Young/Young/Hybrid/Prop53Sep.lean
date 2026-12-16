/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Prop53Bound

/-!
# The separated shifted integrand (blueprint, Prop. 5.3)

In the shifted integral of `S_{≤Y}` the pair `(x, y)` carries
`1[(c, kg) = 1] α_x χ(x₁)\bar χ(x₂) \bar{α_y χ(y₁)\bar χ(y₂)} δ_{kg}^{(c)}(s)`, `g = x₁x₂y₁y₂`.

* `charPart_delta_eq`: this is `1[(c, k) = 1] Σ_{S} ∏_{p ∈ S} f_p(s) · A^S_x χ \bar{A'^S_y χ}`,
  with `S` running over the subsets of a fixed finite set of primes (`primeBox k N`),
  `A^S_x = 1[S ⊆ P(kx₁x₂)] α_x δ_{kx₁x₂}(s)` (`sepCoeff`) and `A'^S` the same with `\bar δ`.
  The coprimality `(c, g) = 1` is automatic, since otherwise a character value vanishes, and on
  it `δ^{(c)} = δ^{(1)}`.
* `sum_sepCoeff_le`: `Σ_S |∏_S f_p| Σ_x |A^S_x|² ≪ (kN)^{3ε} Σ |α|²` on `Re s ≥ ε`, and the
  same for `A'^S`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid

/-- A finite set of primes containing those of `k a b` for every `(a, b) ∈ pairs N`. -/
noncomputable def primeBox (k : ℕ) (N : ℝ) : Finset ℕ := (k * (⌊N⌋₊).factorial).primeFactors

/-- `f_p(s) = δ_p(s)⁻¹ − 1`, the separating factor. -/
noncomputable def sepF (s : ℂ) (p : ℕ) : ℂ := (deltaLoc 1 s p)⁻¹ - 1

open scoped Classical in
/-- `A^S_x = 1[S ⊆ P(kx₁x₂)] α_x δ_{kx₁x₂}(s)`. -/
noncomputable def sepCoeff (α : ℕ × ℕ → ℂ) (k : ℕ) (S : Finset ℕ) (s : ℂ) (u : ℕ × ℕ) : ℂ :=
  if S ⊆ (k * u.1 * u.2).primeFactors then α u * deltaFac 1 (k * u.1 * u.2) s else 0

open scoped Classical in
/-- `A'^S_y = 1[S ⊆ P(ky₁y₂)] α_y \bar{δ_{ky₁y₂}(s)}`. -/
noncomputable def sepCoeff' (α : ℕ × ℕ → ℂ) (k : ℕ) (S : Finset ℕ) (s : ℂ) (u : ℕ × ℕ) : ℂ :=
  if S ⊆ (k * u.1 * u.2).primeFactors then α u * conj (deltaFac 1 (k * u.1 * u.2) s) else 0

theorem primeFactors_subset_primeBox {k : ℕ} (hk : k ≠ 0) {N : ℝ} {u : ℕ × ℕ}
    (hu : u ∈ pairs N) : (k * u.1 * u.2).primeFactors ⊆ primeBox k N := by
  obtain ⟨h1, h2, h3⟩ := mem_pairs hu
  have hle : u.1 * u.2 ≤ ⌊N⌋₊ := Nat.le_floor (by push_cast; exact h3)
  refine Nat.primeFactors_mono ?_ (mul_ne_zero hk (Nat.factorial_ne_zero _))
  rw [mul_assoc]
  exact mul_dvd_mul_left k (Nat.dvd_factorial (by positivity) hle)

theorem deltaFac_eq_of_coprime {c d : ℕ} (h : Nat.Coprime c d) (s : ℂ) :
    deltaFac c d s = deltaFac 1 d s := by
  rw [deltaFac_eq_prod, deltaFac_eq_prod]
  refine prod_congr rfl fun p hp ↦ ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hpc : ¬ p ∣ c := fun hpc ↦ by
    have := Nat.dvd_gcd hpc hpd
    rw [h] at this
    exact hp'.one_lt.ne' (Nat.dvd_one.1 this)
  have hp1 : ¬ p ∣ 1 := fun h1 ↦ hp'.one_lt.ne' (Nat.dvd_one.1 h1)
  unfold deltaLoc
  rw [if_neg hpc, if_neg hp1]

theorem coprime_of_char_ne_zero {q : ℕ} {χ : DirichletCharacter ℂ q} {n : ℕ} (h : χ n ≠ 0) :
    Nat.Coprime q n :=
  Nat.coprime_comm.1 (by by_contra h'; exact h (char_natCast_eq_zero χ h'))

/-- The term vanishes unless `(c, x₁x₂y₁y₂) = 1`. -/
theorem twist_mul_eq_zero (A A' : ℕ × ℕ → ℂ) (x : Σ j : ℕ, DirichletCharacter ℂ j)
    {u v : ℕ × ℕ} (h : ¬ Nat.Coprime x.1 (u.1 * u.2 * v.1 * v.2)) :
    twist A x u * conj (twist A' x v) = 0 := by
  unfold twist
  by_contra hne
  apply h
  have h1 : x.2 u.1 ≠ 0 := fun h0 ↦ hne (by rw [h0]; ring)
  have h2 : x.2 u.2 ≠ 0 := fun h0 ↦ hne (by rw [h0]; simp)
  have h3 : x.2 v.1 ≠ 0 := fun h0 ↦ hne (by rw [h0]; simp)
  have h4 : x.2 v.2 ≠ 0 := fun h0 ↦ hne (by rw [h0]; simp)
  exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
    (coprime_of_char_ne_zero h1) (coprime_of_char_ne_zero h2)) (coprime_of_char_ne_zero h3))
    (coprime_of_char_ne_zero h4)

theorem charPart_eq_twist (α : ℕ × ℕ → ℂ) (x : Σ j : ℕ, DirichletCharacter ℂ j) (u v : ℕ × ℕ) :
    charPart α x u v = twist α x u * conj (twist α x v) := rfl

open scoped Classical in
/-- **The separated integrand**: `1[(c, kg) = 1] charPart · δ_{kg}^{(c)}(s)` is
`1[(c, k) = 1] Σ_{S ⊆ primeBox} ∏_S f_p(s) · A^S_x χ \bar{A'^S_y χ}`. -/
theorem charPart_delta_eq (α : ℕ × ℕ → ℂ) {k : ℕ} (hk : k ≠ 0) {N : ℝ} {u v : ℕ × ℕ}
    (hu : u ∈ pairs N) (hv : v ∈ pairs N) (x : Σ j : ℕ, DirichletCharacter ℂ j) {s : ℂ}
    (hs : 0 < s.re) :
    (if Nat.Coprime x.1 (k * (u.1 * u.2 * v.1 * v.2)) then
        charPart α x u v * deltaFac x.1 (k * (u.1 * u.2 * v.1 * v.2)) s else 0) =
      if Nat.Coprime x.1 k then
        ∑ S ∈ (primeBox k N).powerset, (∏ p ∈ S, sepF s p) *
          (twist (sepCoeff α k S s) x u * conj (twist (sepCoeff' α k S s) x v))
      else 0 := by
  obtain ⟨hu1, hu2, -⟩ := mem_pairs hu
  obtain ⟨hv1, hv2, -⟩ := mem_pairs hv
  by_cases hg : Nat.Coprime x.1 (u.1 * u.2 * v.1 * v.2)
  swap
  · have h0 : ∀ S, twist (sepCoeff α k S s) x u * conj (twist (sepCoeff' α k S s) x v) = 0 :=
      fun S ↦ twist_mul_eq_zero _ _ x hg
    rw [if_neg (fun h ↦ hg (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) h))]
    simp [h0]
  have hiff : Nat.Coprime x.1 (k * (u.1 * u.2 * v.1 * v.2)) ↔ Nat.Coprime x.1 k := by
    rw [Nat.coprime_mul_iff_right]; tauto
  by_cases hck : Nat.Coprime x.1 k
  swap
  · rw [if_neg (fun h ↦ hck (hiff.1 h)), if_neg hck]
  rw [if_pos (hiff.2 hck), if_pos hck, deltaFac_eq_of_coprime (hiff.2 hck),
    deltaFac_sep hs hk (by omega) (by omega) (by omega) (by omega)]
  set Pu := (k * u.1 * u.2).primeFactors
  set Pv := (k * v.1 * v.2).primeFactors
  have hterm : ∀ S ∈ (primeBox k N).powerset, (∏ p ∈ S, sepF s p) *
      (twist (sepCoeff α k S s) x u * conj (twist (sepCoeff' α k S s) x v)) =
      if S ⊆ Pu ∧ S ⊆ Pv then (∏ p ∈ S, ((deltaLoc 1 s p)⁻¹ - 1)) *
        (charPart α x u v * (deltaFac 1 (k * u.1 * u.2) s * deltaFac 1 (k * v.1 * v.2) s))
      else 0 := by
    intro S _
    unfold twist sepCoeff sepCoeff' charPart sepF
    by_cases h1 : S ⊆ Pu
    · by_cases h2 : S ⊆ Pv
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
        simp only [map_mul, Complex.conj_conj]
        ring
      · rw [if_neg h2, if_neg (show ¬ (S ⊆ Pu ∧ S ⊆ Pv) from fun h ↦ h2 h.2)]; simp
    · rw [if_neg h1, if_neg (show ¬ (S ⊆ Pu ∧ S ⊆ Pv) from fun h ↦ h1 h.1)]; simp
  rw [sum_congr rfl hterm, ← sum_filter]
  have hfil : (primeBox k N).powerset.filter (fun S ↦ S ⊆ Pu ∧ S ⊆ Pv) = (Pu ∩ Pv).powerset := by
    ext S
    simp only [mem_filter, mem_powerset, subset_inter_iff]
    constructor
    · exact fun h ↦ h.2
    · exact fun h ↦ ⟨h.1.trans (primeFactors_subset_primeBox hk hu), h⟩
  rw [hfil, mul_sum, mul_sum]
  exact sum_congr rfl fun S _ ↦ by ring

theorem norm_sepF_le {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : ε ≤ s.re) :
    ‖sepF s p‖ ≤ 1 + 2 * (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
  have := norm_deltaLoc_inv_le hε (c := 1) hp hs
  have h2 := norm_sub_le ((deltaLoc 1 s p)⁻¹) 1
  rw [norm_one] at h2
  unfold sepF
  linarith

open scoped Classical in
/-- `Σ_{S ⊆ box} 1[S ⊆ P] |∏_S f_p| ≪ a^ε` for `P = P(a)`. -/
theorem sum_powerset_norm_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (box : Finset ℕ) (a : ℕ), a ≠ 0 → a.primeFactors ⊆ box → ∀ s : ℂ,
      ε ≤ s.re →
      ∑ S ∈ box.powerset, (if S ⊆ a.primeFactors then ‖∏ p ∈ S, sepF s p‖ else 0) ≤
        K * (a : ℝ) ^ ε := by
  set B := 2 + 2 * (1 - (2 : ℝ) ^ (-ε))⁻¹
  have h1 := two_rpow_neg_lt_one hε
  have hB : 1 ≤ B := by
    have : 0 ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ := inv_nonneg.2 (by linarith)
    linarith
  obtain ⟨K, hK, hKb⟩ := pow_card_primeFactors_le hB hε
  refine ⟨K, hK, fun box a ha hbox s hs ↦ ?_⟩
  rw [← sum_filter]
  have hfil : box.powerset.filter (fun S ↦ S ⊆ a.primeFactors) = a.primeFactors.powerset := by
    ext S
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hbox, h⟩⟩
  rw [hfil]
  calc ∑ S ∈ a.primeFactors.powerset, ‖∏ p ∈ S, sepF s p‖
      = ∑ S ∈ a.primeFactors.powerset, ∏ p ∈ S, ‖sepF s p‖ :=
        sum_congr rfl fun S _ ↦ norm_prod _ _
    _ = ∏ p ∈ a.primeFactors, (1 + ‖sepF s p‖) := (prod_one_add _).symm
    _ ≤ ∏ p ∈ a.primeFactors, B := by
        refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
        have := norm_sepF_le hε (Nat.prime_of_mem_primeFactors hp) hs
        linarith
    _ = B ^ a.primeFactors.card := prod_const B
    _ ≤ K * (a : ℝ) ^ ε := hKb a ha

open scoped Classical in
/-- **The separated coefficients are small on average**:
`Σ_S |∏_S f_p(s)| Σ_x |A^S_x|² ≤ K (kN)^{3ε} Σ |α|²` on `Re s ≥ ε`, for `A^S = sepCoeff` and
`A'^S = sepCoeff'`. -/
theorem sum_sepCoeff_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (α : ℕ × ℕ → ℂ) (k : ℕ), k ≠ 0 → ∀ N : ℝ, ∀ s : ℂ, ε ≤ s.re →
      ∑ S ∈ (primeBox k N).powerset, ‖∏ p ∈ S, sepF s p‖ *
          ∑ u ∈ pairs N, (‖sepCoeff α k S s u‖ ^ 2 + ‖sepCoeff' α k S s u‖ ^ 2) ≤
        K * ((k : ℝ) * N) ^ (3 * ε) * ∑ u ∈ pairs N, ‖α u‖ ^ 2 := by
  obtain ⟨K₁, hK₁, h₁⟩ := norm_deltaFac_le hε
  obtain ⟨K₂, hK₂, h₂⟩ := sum_powerset_norm_le hε
  refine ⟨2 * K₁ ^ 2 * K₂, by positivity, fun α k hk N s hs ↦ ?_⟩
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun u hu ↦ ?_
  obtain ⟨hu1, hu2, hu3⟩ := mem_pairs hu
  set a := k * u.1 * u.2 with ha
  have ha0 : a ≠ 0 := by positivity
  have hδ := h₁ 1 a ha0 s hs
  have hpt : ∀ S ∈ (primeBox k N).powerset,
      ‖∏ p ∈ S, sepF s p‖ * (‖sepCoeff α k S s u‖ ^ 2 + ‖sepCoeff' α k S s u‖ ^ 2) ≤
        (if S ⊆ a.primeFactors then ‖∏ p ∈ S, sepF s p‖ else 0) *
          (2 * (K₁ * (a : ℝ) ^ ε) ^ 2 * ‖α u‖ ^ 2) := by
    intro S _
    unfold sepCoeff sepCoeff'
    by_cases hS : S ⊆ a.primeFactors
    · rw [← ha, if_pos hS, if_pos hS, if_pos hS, norm_mul, norm_mul, Complex.norm_conj]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h0 : 0 ≤ ‖deltaFac 1 a s‖ := norm_nonneg _
      have : ‖deltaFac 1 a s‖ ^ 2 ≤ (K₁ * (a : ℝ) ^ ε) ^ 2 := pow_le_pow_left₀ h0 hδ 2
      nlinarith [sq_nonneg ‖α u‖]
    · rw [← ha, if_neg hS, if_neg hS, if_neg hS]; simp
  refine (sum_le_sum hpt).trans ?_
  rw [← sum_mul]
  have hsum := h₂ (primeBox k N) a ha0 (primeFactors_subset_primeBox hk hu) s hs
  have hak : (a : ℝ) ≤ k * N := by
    rw [ha]; push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hu3 (Nat.cast_nonneg _)
  have hapos : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hpow : (a : ℝ) ^ ε ≤ ((k : ℝ) * N) ^ ε := Real.rpow_le_rpow hapos hak hε.le
  have hpow3 : ((k : ℝ) * N) ^ (3 * ε) = (((k : ℝ) * N) ^ ε) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hapos.trans hak)]; ring_nf
  have hX : 0 ≤ (a : ℝ) ^ ε := by positivity
  rw [hpow3]
  have hS0 : 0 ≤ ∑ S ∈ (primeBox k N).powerset,
      (if S ⊆ a.primeFactors then ‖∏ p ∈ S, sepF s p‖ else 0) :=
    sum_nonneg fun S _ ↦ by split_ifs <;> positivity
  calc (∑ S ∈ (primeBox k N).powerset, if S ⊆ a.primeFactors then ‖∏ p ∈ S, sepF s p‖ else 0) *
        (2 * (K₁ * (a : ℝ) ^ ε) ^ 2 * ‖α u‖ ^ 2)
      ≤ (K₂ * (a : ℝ) ^ ε) * (2 * (K₁ * (a : ℝ) ^ ε) ^ 2 * ‖α u‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = 2 * K₁ ^ 2 * K₂ * ((a : ℝ) ^ ε) ^ 3 * ‖α u‖ ^ 2 := by ring
    _ ≤ 2 * K₁ ^ 2 * K₂ * (((k : ℝ) * N) ^ ε) ^ 3 * ‖α u‖ ^ 2 := by
        gcongr
    _ = _ := by ring

end Young.Hybrid
