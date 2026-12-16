/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Prop53Sep

/-!
# `S_{≤Y}` = residue term + shifted integral (blueprint, Prop. 5.3)

* `smoothSumSmall_split`: `S_{≤Y} = smallPart (main) + smallPart (shift)`, where `smallPart F`
  is the regrouped sum with `F r c g` in place of the evaluated moduli sum. The main term is
  the residue `w̃(1) (Q/rc) P(1) ν_c(1) δ_{kg}^{(c)}(1)`; the shift term is
  `(1/2π) ∫ w̃(ε+iy) (Q/rc)^{ε+iy} Z_{c,kg}(ε+iy) dy`.
* `integrable_phiLine`: `Φ(y) = w̃(ε+iy) ζ(ε+iy) P(ε+iy)` is integrable on `ℝ` for `0 < ε < 1`.
* `smallShift_eq`: the shift term is `(1/2π) ∫ Φ(y) H(y) dy`, where `H(y)` is a finite sum in
  which every factor other than `Φ` is bounded on the line.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

open Complex in
/-- The main-term weight `w̃(1) (Q/rc) P(1) ν_c(1) δ_{kg}^{(c)}(1)`. -/
noncomputable def mainF (w : YWeight) (Q : ℝ) (k r c g : ℕ) : ℂ :=
  mellinW w 1 * ((Q / (r * c) : ℝ) : ℂ) * (eProd 1 * nuFac c 1 * deltaFac c (k * g) 1)

open Complex in
/-- The shift weight `(1/2π) ∫ w̃(ε+iy) (Q/rc)^{ε+iy} Z_{c,kg}(ε+iy) dy`. -/
noncomputable def shiftF (w : YWeight) (Q ε : ℝ) (k r c g : ℕ) : ℂ :=
  1 / (2 * Real.pi) * ∫ y : ℝ, mellinW w (ε + y * I) * ((Q / (r * c) : ℝ) : ℂ) ^ (ε + y * I) *
    zCont c (k * g) (ε + y * I)

/-- The conditions of a term of the shifted `S_{≤Y}`. -/
def smallCond (Y : ℝ) (k r : ℕ) (x : Σ j : ℕ, DirichletCharacter ℂ j) (u v : ℕ × ℕ) : Prop :=
  ((x.1 * r : ℕ) : ℝ) ≤ Y ∧ orthCond (r * k) u v ∧
    Nat.Coprime x.1 (k * (u.1 * u.2 * v.1 * v.2)) ∧ ∀ p, p.Prime → p ∣ r → p ∣ k

open scoped Classical in
/-- `S_{≤Y}` with the moduli sum replaced by `(c/φ(c)) F(r, c, g)`. -/
noncomputable def smallPart (w : YWeight) (Q T N Y : ℝ) (k : ℕ) (α : ℕ × ℕ → ℂ)
    (F : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ x ∈ allPrim ⌊2 * Q⌋₊, ∑ r ∈ moduliW Q, ∑ u ∈ pairs N, ∑ v ∈ pairs N,
    (if smallCond Y k r x u v then
      ((r * k : ℕ) : ℂ) * charPart α x u v *
        ((x.1 : ℂ) / (x.1.totient : ℂ) * F r x.1 (u.1 * u.2 * v.1 * v.2))
    else 0) * wHat w T (logRatio u v)

theorem one_le_of_mem_moduliW {Q : ℝ} {r : ℕ} (hr : r ∈ moduliW Q) : 1 ≤ r :=
  (mem_Icc.1 hr).1

/-- **Prop 5.3 (identity)**: `S_{≤Y}` is the residue term plus the shifted integral. -/
theorem smoothSumSmall_split (w : YWeight) {Q T N Y ε : ℝ} {k : ℕ} (hk : 1 ≤ k) (hQ : 0 < Q)
    (hT : 0 < T) (hε : 0 < ε) (hε1 : ε < 1) (α : ℕ × ℕ → ℂ) :
    ((smoothSumP w (k := k) (fun _ ψ ↦ (charSize ψ : ℝ) ≤ Y) Q T N α : ℝ) : ℂ) =
      smallPart w Q T N Y k α (mainF w Q k) + smallPart w Q T N Y k α (shiftF w Q ε k) := by
  classical
  rw [smoothSumSmall_regroup w hk hT α]
  unfold smallPart
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u hu ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v hv ↦ ?_
  obtain ⟨hu1, hu2, -⟩ := mem_pairs hu
  obtain ⟨hv1, hv2, -⟩ := mem_pairs hv
  have hc0 : x.1 ≠ 0 := by have := (mem_allPrim.1 hx).1.1; omega
  have hr0 : r ≠ 0 := by have := one_le_of_mem_moduliW hr; omega
  have hg0 : u.1 * u.2 * v.1 * v.2 ≠ 0 := by positivity
  rw [moduliSum_eq w hQ hε hε1 (by omega) hg0 hr0 hc0]
  unfold smallCond mainF shiftF
  by_cases h1 : ((x.1 * r : ℕ) : ℝ) ≤ Y ∧ orthCond (r * k) u v
  · by_cases h2 : Nat.Coprime x.1 (k * (u.1 * u.2 * v.1 * v.2)) ∧ ∀ p, p.Prime → p ∣ r → p ∣ k
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1.1, h1.2, h2.1, h2.2⟩,
        if_pos ⟨h1.1, h1.2, h2.1, h2.2⟩]
      ring
    · rw [if_pos h1, if_neg h2, if_neg (fun h ↦ h2 ⟨h.2.2.1, h.2.2.2⟩),
        if_neg (fun h ↦ h2 ⟨h.2.2.1, h.2.2.2⟩)]
      ring
  · rw [if_neg h1, if_neg (fun h ↦ h1 ⟨h.1, h.2.1⟩), if_neg (fun h ↦ h1 ⟨h.1, h.2.1⟩)]
    ring

open Complex in
/-- `Φ(y) = w̃(ε+iy) ζ(ε+iy) P(ε+iy)`. -/
noncomputable def phiLine (w : YWeight) (ε y : ℝ) : ℂ :=
  mellinW w (ε + y * I) * riemannZeta (ε + y * I) * eProd (ε + y * I)

open Complex in
theorem line_ne_one {ε : ℝ} (hε1 : ε < 1) (y : ℝ) : (ε : ℂ) + y * I ≠ 1 := by
  intro h
  have := congrArg re h
  simp at this
  linarith

open Complex in
theorem continuous_phiLine (w : YWeight) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Continuous (phiLine w ε) := by
  have hl : Continuous fun y : ℝ ↦ (ε : ℂ) + y * I := by fun_prop
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  unfold phiLine
  have hre : 0 < ((ε : ℂ) + y * I).re := by simpa using hε
  refine ((((differentiable_mellinW w).continuous.comp hl).continuousAt).mul ?_).mul ?_
  · exact ContinuousAt.comp (f := fun y : ℝ ↦ (ε : ℂ) + y * I) (x := y)
      (differentiableAt_riemannZeta (line_ne_one hε1 y)).continuousAt hl.continuousAt
  · exact ContinuousAt.comp (f := fun y : ℝ ↦ (ε : ℂ) + y * I) (x := y)
      (differentiableOn_eProd.differentiableAt
        ((isOpen_lt continuous_const continuous_re).mem_nhds hre)).continuousAt hl.continuousAt

open Complex in
/-- `|Φ(y)| (1 + |y|)² ≤ K`. -/
theorem norm_phiLine_le (w : YWeight) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ K, ∀ y : ℝ, ‖phiLine w ε y‖ * (1 + |y|) ^ 2 ≤ K := by
  obtain ⟨KM, hKM⟩ := norm_mellinW_le w hε
  obtain ⟨C, hC⟩ := norm_eProd_le hε
  set Z := (1 - ε)⁻¹ + 1 + 1 / ε
  refine ⟨KM * Z * max C 0, fun y ↦ ?_⟩
  set s : ℂ := ε + y * I
  have hsre : s.re = ε := by simp [s]
  have hsim : s.im = y := by simp [s]
  have hM := hKM s (by rw [hsre]) (by rw [hsre]; linarith)
  rw [hsim] at hM
  have hE : ‖eProd s‖ ≤ max C 0 := (hC s (by rw [hsre])).trans (le_max_left _ _)
  have hζ : ‖riemannZeta s‖ ≤ Z * (1 + |y|) := by
    have h := norm_riemannZeta_le hε (s := s) (by rw [hsre]) (line_ne_one hε1 y)
    have h1 : 1 - ε ≤ ‖s - 1‖ := by
      have := abs_re_le_norm (s - 1)
      rw [sub_re, hsre, one_re, abs_of_neg (by linarith)] at this
      linarith
    have h2 : ‖s - 1‖⁻¹ ≤ (1 - ε)⁻¹ := inv_anti₀ (by linarith) h1
    have h3 : ‖s‖ ≤ 1 + |y| := by
      have := Complex.norm_le_abs_re_add_abs_im s
      rw [hsre, hsim, abs_of_pos hε] at this; linarith
    have hy : 0 ≤ |y| := abs_nonneg y
    have hZ1 : 0 ≤ (1 - ε)⁻¹ := inv_nonneg.2 (by linarith)
    calc ‖riemannZeta s‖ ≤ ‖s - 1‖⁻¹ + 1 + ‖s‖ / ε := h
      _ ≤ (1 - ε)⁻¹ + 1 + (1 + |y|) / ε := by gcongr
      _ ≤ Z * (1 + |y|) := by
          simp only [Z]
          rw [add_mul, add_mul, div_eq_mul_inv, one_div]
          nlinarith [mul_nonneg hZ1 hy, inv_nonneg.2 hε.le]
  have hKM0 : 0 ≤ KM := le_trans (by positivity) hM
  calc ‖phiLine w ε y‖ * (1 + |y|) ^ 2
      = ‖mellinW w s‖ * ‖riemannZeta s‖ * ‖eProd s‖ * (1 + |y|) ^ 2 := by
        simp only [phiLine, norm_mul, s]
    _ ≤ ‖mellinW w s‖ * (Z * (1 + |y|)) * max C 0 * (1 + |y|) ^ 2 := by gcongr
    _ = (‖mellinW w s‖ * (1 + |y|) ^ 3) * Z * max C 0 := by ring
    _ ≤ KM * Z * max C 0 := by gcongr

theorem integrable_phiLine (w : YWeight) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Integrable (phiLine w ε) := by
  obtain ⟨K, hK⟩ := norm_phiLine_le w hε hε1
  exact integrable_of_decay (continuous_phiLine w hε hε1) (K := K) (p := 2) le_rfl hK

open Complex in
/-- The bounded factor `(Q/rc)^s ν_c(s) δ_{kg}^{(c)}(s)` on the line `s = ε + iy`. -/
noncomputable def lineB (Q ε : ℝ) (k r c g : ℕ) (y : ℝ) : ℂ :=
  ((Q / (r * c) : ℝ) : ℂ) ^ ((ε : ℂ) + y * I) * nuFac c (ε + y * I) * deltaFac c (k * g) (ε + y * I)

open Complex in
theorem shiftF_eq (w : YWeight) (Q ε : ℝ) (k r c g : ℕ) :
    shiftF w Q ε k r c g = 1 / (2 * Real.pi) * ∫ y : ℝ, phiLine w ε y * lineB Q ε k r c g y := by
  unfold shiftF
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [phiLine, lineB, zCont]
  ring

open Complex in
theorem integrable_phiLine_mul_lineB (w : YWeight) {Q ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hQ : 0 < Q) (k : ℕ) {r c g : ℕ} (hr : r ≠ 0) (hc : c ≠ 0) (hkg : k * g ≠ 0) :
    Integrable fun y ↦ phiLine w ε y * lineB Q ε k r c g y := by
  obtain ⟨K₁, -, h₁⟩ := norm_nuFac_le hε
  obtain ⟨K₂, -, h₂⟩ := norm_deltaFac_le hε
  have hX : 0 < Q / (r * c) := by positivity
  have hl : Continuous fun y : ℝ ↦ (ε : ℂ) + y * I := by fun_prop
  have hre : ∀ y : ℝ, 0 < ((ε : ℂ) + y * I).re := fun y ↦ by simpa using hε
  refine (integrable_phiLine w hε hε1).mul_bdd (c := (Q / (r * c)) ^ ε * (K₁ * (c : ℝ) ^ ε) *
    (K₂ * ((k * g : ℕ) : ℝ) ^ ε)) ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
  · refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun y ↦ ?_)
    unfold lineB
    refine ((Continuous.const_cpow hl (Or.inr fun y ↦ ?_)).continuousAt.mul ?_).mul ?_
    · intro h; have := congrArg re h; simp at this; linarith
    · exact ContinuousAt.comp (f := fun y : ℝ ↦ (ε : ℂ) + y * I) (x := y)
        (differentiableAt_nuFac c (hre y)).continuousAt hl.continuousAt
    · exact ContinuousAt.comp (f := fun y : ℝ ↦ (ε : ℂ) + y * I) (x := y)
        (differentiableAt_deltaFac c (k * g) (hre y)).continuousAt hl.continuousAt
  · unfold lineB
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hX]
    have hre' : ((ε : ℂ) + y * I).re = ε := by simp
    have hs : ε ≤ ((ε : ℂ) + y * I).re := hre'.ge
    rw [hre']
    have h1 := h₁ c hc _ hs
    have h2 := h₂ c (k * g) hkg _ hs
    have hK1 : 0 ≤ K₁ * (c : ℝ) ^ ε := (norm_nonneg _).trans h1
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (norm_nonneg _)
      (mul_nonneg (by positivity) hK1)

open scoped Classical in
open Complex in
/-- The `y`-integrand `H(y)` of the shifted integral, without `Φ`. -/
noncomputable def shiftH (w : YWeight) (Q T N Y ε : ℝ) (k : ℕ) (α : ℕ × ℕ → ℂ) (y : ℝ) : ℂ :=
  ∑ x ∈ allPrim ⌊2 * Q⌋₊, ∑ r ∈ moduliW Q, ∑ u ∈ pairs N, ∑ v ∈ pairs N,
    (if smallCond Y k r x u v then
      ((r * k : ℕ) : ℂ) * charPart α x u v *
        ((x.1 : ℂ) / (x.1.totient : ℂ) * lineB Q ε k r x.1 (u.1 * u.2 * v.1 * v.2) y)
    else 0) * wHat w T (logRatio u v)

open scoped Classical in
/-- **The shifted integral as one `y`-integral**: `smallPart (shift) = (1/2π) ∫ Φ(y) H(y) dy`. -/
theorem smallShift_eq (w : YWeight) {Q T N Y ε : ℝ} {k : ℕ} (hk : 1 ≤ k) (hQ : 0 < Q)
    (hε : 0 < ε) (hε1 : ε < 1) (α : ℕ × ℕ → ℂ) :
    smallPart w Q T N Y k α (shiftF w Q ε k) =
      1 / (2 * Real.pi) * ∫ y : ℝ, phiLine w ε y * shiftH w Q T N Y ε k α y := by
  set f : (Σ j : ℕ, DirichletCharacter ℂ j) → ℕ → ℕ × ℕ → ℕ × ℕ → ℝ → ℂ := fun x r u v y ↦
    phiLine w ε y * ((if smallCond Y k r x u v then
      ((r * k : ℕ) : ℂ) * charPart α x u v *
        ((x.1 : ℂ) / (x.1.totient : ℂ) * lineB Q ε k r x.1 (u.1 * u.2 * v.1 * v.2) y)
    else 0) * wHat w T (logRatio u v)) with hf
  have hint : ∀ x ∈ allPrim ⌊2 * Q⌋₊, ∀ r ∈ moduliW Q, ∀ u ∈ pairs N, ∀ v ∈ pairs N, Integrable (f x r u v) := by
    intro x hx r hr u hu v hv
    obtain ⟨hu1, hu2, -⟩ := mem_pairs hu
    obtain ⟨hv1, hv2, -⟩ := mem_pairs hv
    have hc0 : x.1 ≠ 0 := by have := (mem_allPrim.1 hx).1.1; omega
    have hr0 : r ≠ 0 := by have := one_le_of_mem_moduliW hr; omega
    have hkg : k * (u.1 * u.2 * v.1 * v.2) ≠ 0 := by positivity
    simp only [hf]
    split_ifs
    · refine ((integrable_phiLine_mul_lineB w hε hε1 hQ k hr0 hc0 hkg).const_mul
        (((r * k : ℕ) : ℂ) * charPart α x u v * ((x.1 : ℂ) / (x.1.totient : ℂ)) *
          wHat w T (logRatio u v))).congr (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only; ring
    · simp
  have hR : ∫ y : ℝ, phiLine w ε y * shiftH w Q T N Y ε k α y =
      ∑ x ∈ allPrim ⌊2 * Q⌋₊, ∑ r ∈ moduliW Q, ∑ u ∈ pairs N, ∑ v ∈ pairs N, ∫ y, f x r u v y := by
    have e : (fun y ↦ phiLine w ε y * shiftH w Q T N Y ε k α y) =
        fun y ↦ ∑ x ∈ allPrim ⌊2 * Q⌋₊, ∑ r ∈ moduliW Q, ∑ u ∈ pairs N, ∑ v ∈ pairs N, f x r u v y := by
      ext y; simp only [shiftH, hf, mul_sum]
    rw [e, integral_finsetSum _ fun x hx ↦ integrable_finsetSum _ fun r hr ↦
      integrable_finsetSum _ fun u hu ↦ integrable_finsetSum _ fun v hv ↦ hint x hx r hr u hu v hv]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [integral_finsetSum _ fun r hr ↦ integrable_finsetSum _ fun u hu ↦
      integrable_finsetSum _ fun v hv ↦ hint x hx r hr u hu v hv]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [integral_finsetSum _ fun u hu ↦ integrable_finsetSum _ fun v hv ↦ hint x hx r hr u hu v hv]
    refine sum_congr rfl fun u hu ↦ ?_
    rw [integral_finsetSum _ fun v hv ↦ hint x hx r hr u hu v hv]
  rw [hR]
  unfold smallPart
  simp only [mul_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun r _ ↦ sum_congr rfl fun u _ ↦
    sum_congr rfl fun v _ ↦ ?_
  simp only [hf]
  split_ifs
  · rw [shiftF_eq]
    have e : (fun y ↦ phiLine w ε y * (((r * k : ℕ) : ℂ) * charPart α x u v *
        ((x.1 : ℂ) / (x.1.totient : ℂ) * lineB Q ε k r x.1 (u.1 * u.2 * v.1 * v.2) y) *
          wHat w T (logRatio u v))) = fun y ↦ (((r * k : ℕ) : ℂ) * charPart α x u v *
            ((x.1 : ℂ) / (x.1.totient : ℂ)) * wHat w T (logRatio u v)) *
              (phiLine w ε y * lineB Q ε k r x.1 (u.1 * u.2 * v.1 * v.2) y) := by
      ext y; ring
    rw [e, integral_const_mul]
    ring
  · simp

open scoped Classical in
open Complex in
/-- The `c`-weight `κ_r(c) = 1[cr ≤ Y, (c, k) = 1] (c/φ(c)) (Q/rc)^s ν_c(s)`. -/
noncomputable def kappa (Q Y ε : ℝ) (k r : ℕ) (y : ℝ) (c : ℕ) : ℂ :=
  if ((c * r : ℕ) : ℝ) ≤ Y ∧ Nat.Coprime c k then
    (c : ℂ) / (c.totient : ℂ) * (((Q / (r * c) : ℝ) : ℂ) ^ ((ε : ℂ) + y * I) * nuFac c (ε + y * I))
  else 0

open scoped Classical in
/-- The separated bilinear form for `(r, S)` and the character `x`. -/
noncomputable def sepForm (w : YWeight) (T N ε : ℝ) (k r : ℕ) (α : ℕ × ℕ → ℂ) (S : Finset ℕ)
    (y : ℝ) (x : Σ j : ℕ, DirichletCharacter ℂ j) : ℂ :=
  ∑ u ∈ pairs N, ∑ v ∈ pairs N,
    if orthCond (r * k) u v then
      twist (sepCoeff α k S (ε + y * Complex.I)) x u *
        conj (twist (sepCoeff' α k S (ε + y * Complex.I)) x v) * wHat w T (logRatio u v)
    else 0

open scoped Classical in
/-- The term of the separated `H(y)`. -/
noncomputable def sepTerm (w : YWeight) (Q T N Y ε : ℝ) (k : ℕ) (α : ℕ × ℕ → ℂ) (y : ℝ)
    (x : Σ j : ℕ, DirichletCharacter ℂ j) (r : ℕ) (S : Finset ℕ) (u v : ℕ × ℕ) : ℂ :=
  ((if ∀ p, p.Prime → p ∣ r → p ∣ k then ((r * k : ℕ) : ℂ) else 0) *
    ∏ p ∈ S, sepF (ε + y * Complex.I) p) * kappa Q Y ε k r y x.1 *
    (if orthCond (r * k) u v then
      twist (sepCoeff α k S (ε + y * Complex.I)) x u *
        conj (twist (sepCoeff' α k S (ε + y * Complex.I)) x v) * wHat w T (logRatio u v)
    else 0)

open scoped Classical in
open Complex in
theorem shiftH_term_eq (w : YWeight) {Q T N Y ε : ℝ} {k : ℕ} (hk : k ≠ 0) (hε : 0 < ε)
    (α : ℕ × ℕ → ℂ) (y : ℝ) (x : Σ j : ℕ, DirichletCharacter ℂ j) (r : ℕ) {u v : ℕ × ℕ}
    (hu : u ∈ pairs N) (hv : v ∈ pairs N) :
    (if smallCond Y k r x u v then
      ((r * k : ℕ) : ℂ) * charPart α x u v *
        ((x.1 : ℂ) / (x.1.totient : ℂ) * lineB Q ε k r x.1 (u.1 * u.2 * v.1 * v.2) y)
    else 0) * wHat w T (logRatio u v) =
      ∑ S ∈ (primeBox k N).powerset, sepTerm w Q T N Y ε k α y x r S u v := by
  have hs : 0 < ((ε : ℂ) + y * I).re := by simpa using hε
  have key := charPart_delta_eq α hk hu hv x hs
  unfold smallCond lineB sepTerm kappa
  by_cases h1 : ((x.1 * r : ℕ) : ℝ) ≤ Y
  swap
  · have h1' : ¬ (x.1 : ℝ) * r ≤ Y := by push_cast at h1; exact h1
    simp [h1']
  by_cases h2 : orthCond (r * k) u v
  swap
  · simp [h2]
  by_cases h4 : ∀ p, p.Prime → p ∣ r → p ∣ k
  swap
  · simp [h4]
  simp only [if_pos h4, h1, h2, true_and, ↓reduceIte]
  generalize hX : ((Q / (r * x.1) : ℝ) : ℂ) ^ ((ε : ℂ) + y * I) = X
  generalize hν : nuFac x.1 (ε + y * I) = ν
  generalize hδ : deltaFac x.1 (k * (u.1 * u.2 * v.1 * v.2)) (ε + y * I) = δ
  generalize hW : wHat w T (logRatio u v) = W
  rw [hδ] at key
  have e1 : (if Nat.Coprime x.1 (k * (u.1 * u.2 * v.1 * v.2)) ∧ ∀ p, p.Prime → p ∣ r → p ∣ k then
      ((r * k : ℕ) : ℂ) * charPart α x u v * ((x.1 : ℂ) / (x.1.totient : ℂ) * (X * ν * δ))
      else 0) * W = ((r * k : ℕ) : ℂ) * ((x.1 : ℂ) / (x.1.totient : ℂ)) * X * ν * W *
        (if Nat.Coprime x.1 (k * (u.1 * u.2 * v.1 * v.2)) then charPart α x u v * δ else 0) := by
    by_cases h3 : Nat.Coprime x.1 (k * (u.1 * u.2 * v.1 * v.2))
    · rw [if_pos ⟨h3, h4⟩, if_pos h3]; ring
    · rw [if_neg (fun h ↦ h3 h.1), if_neg h3]; ring
  rw [e1, key]
  by_cases hck : Nat.Coprime x.1 k
  · rw [if_pos hck, mul_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [if_pos hck]
    ring
  · rw [if_neg hck]
    simp [hck]

open scoped Classical in
/-- **The separated `H(y)`**: `H(y) = Σ_r Σ_S a_{r,S}(y) Σ_χ κ_r(c) B_{r,S}(χ)`, with
`a_{r,S} = 1[r k-smooth] rk ∏_S f_p` and `B_{r,S}(χ)` the bilinear form `sepForm`. -/
theorem shiftH_eq (w : YWeight) {Q T N Y ε : ℝ} {k : ℕ} (hk : k ≠ 0) (hε : 0 < ε)
    (α : ℕ × ℕ → ℂ) (y : ℝ) :
    shiftH w Q T N Y ε k α y =
      ∑ r ∈ moduliW Q, ∑ S ∈ (primeBox k N).powerset,
        ((if ∀ p, p.Prime → p ∣ r → p ∣ k then ((r * k : ℕ) : ℂ) else 0) *
          ∏ p ∈ S, sepF (ε + y * Complex.I) p) *
        ∑ x ∈ allPrim ⌊2 * Q⌋₊, kappa Q Y ε k r y x.1 * sepForm w T N ε k r α S y x := by
  unfold shiftH
  have h1 : ∀ x ∈ allPrim ⌊2 * Q⌋₊, ∀ r ∈ moduliW Q,
      (∑ u ∈ pairs N, ∑ v ∈ pairs N,
        (if smallCond Y k r x u v then
          ((r * k : ℕ) : ℂ) * charPart α x u v *
            ((x.1 : ℂ) / (x.1.totient : ℂ) * lineB Q ε k r x.1 (u.1 * u.2 * v.1 * v.2) y)
        else 0) * wHat w T (logRatio u v)) =
      ∑ S ∈ (primeBox k N).powerset, ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        sepTerm w Q T N Y ε k α y x r S u v := by
    intro x _ r _
    rw [sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ shiftH_term_eq w hk hε α y x r hu hv,
      sum_congr rfl fun u _ ↦ sum_comm]
    exact sum_comm
  rw [sum_congr rfl fun x hx ↦ sum_congr rfl fun r hr ↦ h1 x hx r hr, sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold sepForm sepTerm
  simp only [mul_sum]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  ring

end Young.Hybrid
