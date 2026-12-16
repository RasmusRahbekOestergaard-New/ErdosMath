/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Prop53Expand

/-!
# `S_{≤Y}` regrouped by `(q'*, r_k)` (blueprint, Prop. 5.3)

`sum_small_regroup`: in the expansion of `S_{≤Y}`, collect the moduli `q` with `r_k(q) = r` and
`q'* ∣ q'`. The `q`-dependence of each term is `w(q/Q) q'/φ(q') 1[(q', x₁x₂y₁y₂) = 1]`, so the
`q`-sum is `moduliSum`, which `sum_moduli_eq_shift` evaluates. What is left is
`r k · 1[orth mod rk] α_x χ*(x₁)\bar χ*(x₂) \bar{α_y χ*(y₁)\bar χ*(y₂)}`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid

/-- The character part `α_x χ*(x₁)\bar χ*(x₂) \bar{α_y χ*(y₁)\bar χ*(y₂)}`. -/
noncomputable def charPart (α : ℕ × ℕ → ℂ) (x : Σ j : ℕ, DirichletCharacter ℂ j)
    (u v : ℕ × ℕ) : ℂ :=
  α u * (x.2 u.1 * conj (x.2 u.2)) * conj (α v * (x.2 v.1 * conj (x.2 v.2)))

open scoped Classical in
/-- The moduli sum `Σ_{q : r_k = r, c ∣ q', (q', g) = 1} w(q/Q) q'/φ(q')`. -/
noncomputable def moduliSum (w : YWeight) (Q : ℝ) (k r c g : ℕ) : ℂ :=
  ∑ q ∈ moduliW Q, (if kPart q k = r ∧ c ∣ kCompl q k ∧ Nat.Coprime (kCompl q k) g then
    (w.w (q / Q) : ℂ) * ((kCompl q k : ℂ) / ((kCompl q k).totient : ℂ)) else 0)

open scoped Classical in
/-- All primitive characters of conductor at most `B`. -/
noncomputable def allPrim (B : ℕ) : Finset (Σ j : ℕ, DirichletCharacter ℂ j) :=
  (Icc 1 B).sigma fun j ↦ (univ : Finset (DirichletCharacter ℂ j)).filter (·.IsPrimitive)

theorem mem_allPrim {B : ℕ} {x : Σ j : ℕ, DirichletCharacter ℂ j} :
    x ∈ allPrim B ↔ (1 ≤ x.1 ∧ x.1 ≤ B) ∧ x.2.IsPrimitive := by
  classical
  unfold allPrim
  rw [mem_sigma, mem_Icc, mem_filter]
  simp

open scoped Classical in
theorem smallTerm_eq (w : YWeight) (Q : ℝ) {k q : ℕ} (hq : q ≠ 0) (α : ℕ × ℕ → ℂ)
    {x : Σ j : ℕ, DirichletCharacter ℂ j} (hx : x ∈ primSigma (kCompl q k)) (u v : ℕ × ℕ) :
    smallTerm w Q k α q x u v =
      if orthCond (kPart q k * k) u v then
        ((kPart q k * k : ℕ) : ℂ) * charPart α x u v *
          ((w.w (q / Q) : ℂ) * (if Nat.Coprime (kCompl q k) (u.1 * u.2 * v.1 * v.2) then
            (kCompl q k : ℂ) / ((kCompl q k).totient : ℂ) else 0))
      else 0 := by
  unfold smallTerm charPart
  simp only [liftChar_apply' hx]
  have hqk : ((q * k : ℕ) : ℂ) = ((kPart q k * k : ℕ) : ℂ) * (kCompl q k : ℂ) := by
    rw [← Nat.cast_mul, kPart_mul_mul_kCompl hq]
  rw [hqk]
  set I : ℕ → ℂ := fun n ↦ if Nat.Coprime n (kCompl q k) then 1 else 0 with hIdef
  have hI : ∀ n, conj (I n) = I n := fun n ↦ by simp only [hIdef]; split_ifs <;> simp
  have hprod : (if Nat.Coprime (kCompl q k) (u.1 * u.2 * v.1 * v.2) then
      (kCompl q k : ℂ) / ((kCompl q k).totient : ℂ) else 0) =
      (kCompl q k : ℂ) / ((kCompl q k).totient : ℂ) * (I u.1 * I u.2 * I v.1 * I v.2) := by
    have hc : Nat.Coprime (kCompl q k) (u.1 * u.2 * v.1 * v.2) ↔
        Nat.Coprime u.1 (kCompl q k) ∧ Nat.Coprime u.2 (kCompl q k) ∧
          Nat.Coprime v.1 (kCompl q k) ∧ Nat.Coprime v.2 (kCompl q k) := by
      rw [Nat.coprime_comm, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left,
        Nat.coprime_mul_iff_left]
      tauto
    simp only [hIdef]
    by_cases h : Nat.Coprime (kCompl q k) (u.1 * u.2 * v.1 * v.2)
    · obtain ⟨h1, h2, h3, h4⟩ := hc.1 h
      rw [if_pos h, if_pos h1, if_pos h2, if_pos h3, if_pos h4]; ring
    · rw [if_neg h]
      have : ¬ (Nat.Coprime u.1 (kCompl q k) ∧ Nat.Coprime u.2 (kCompl q k) ∧
          Nat.Coprime v.1 (kCompl q k) ∧ Nat.Coprime v.2 (kCompl q k)) := fun h' ↦ h (hc.2 h')
      by_cases h1 : Nat.Coprime u.1 (kCompl q k)
      · by_cases h2 : Nat.Coprime u.2 (kCompl q k)
        · by_cases h3 : Nat.Coprime v.1 (kCompl q k)
          · have h4 : ¬ Nat.Coprime v.2 (kCompl q k) := fun h4 ↦ this ⟨h1, h2, h3, h4⟩
            rw [if_neg h4]; ring
          · rw [if_neg h3]; ring
        · rw [if_neg h2]; ring
      · rw [if_neg h1]; ring
  rw [hprod]
  by_cases ho : orthCond (kPart q k * k) u v
  · rw [if_pos ho, if_pos ho]
    simp only [map_mul, hIdef, apply_ite (starRingEnd ℂ), map_one, map_zero, Complex.conj_conj]
    push_cast
    split_ifs <;> ring
  · rw [if_neg ho, if_neg ho, mul_zero]

theorem kCompl_le {q : ℕ} (hq : q ≠ 0) (k : ℕ) : kCompl q k ≤ q :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (kCompl_dvd hq k)

theorem kPart_le {q : ℕ} (hq : q ≠ 0) (k : ℕ) : kPart q k ≤ q :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hq) ⟨kCompl q k, (kPart_mul_kCompl hq k).symm⟩

open scoped Classical in
theorem primSigma_eq_filter {Q : ℝ} {q k : ℕ} (hq : q ∈ moduliW Q) :
    primSigma (kCompl q k) = (allPrim ⌊2 * Q⌋₊).filter fun x ↦ x.1 ∣ kCompl q k := by
  have hq0 : q ≠ 0 := by have := (mem_Icc.1 hq).1; omega
  have hc0 := kCompl_ne_zero hq0 k
  ext x
  rw [mem_primSigma, mem_filter, mem_allPrim]
  constructor
  · rintro ⟨⟨hd, _⟩, hp⟩
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hd
    have h1 : 1 ≤ x.1 := Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_dvd_iff] at hd; exact hc0 hd
    exact ⟨⟨⟨h1, hle.trans ((kCompl_le hq0 k).trans (mem_Icc.1 hq).2)⟩, hp⟩, hd⟩
  · rintro ⟨⟨_, hp⟩, hd⟩
    exact ⟨⟨hd, hc0⟩, hp⟩

open scoped Classical in
/-- **`S_{≤Y}` regrouped** by the primitive character `χ*` and `r = r_k`; the `q`-sum becomes
`moduliSum`. -/
theorem sum_small_regroup (w : YWeight) (Q Y N : ℝ) {k : ℕ} (α : ℕ × ℕ → ℂ)
    (W : ℕ × ℕ → ℕ × ℕ → ℂ) :
    ∑ q ∈ moduliW Q, ∑ x ∈ primSigma (kCompl q k), ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        (if ((x.1 * kPart q k : ℕ) : ℝ) ≤ Y then smallTerm w Q k α q x u v else 0) * W u v =
      ∑ x ∈ allPrim ⌊2 * Q⌋₊, ∑ r ∈ moduliW Q, ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        (if ((x.1 * r : ℕ) : ℝ) ≤ Y ∧ orthCond (r * k) u v then
          ((r * k : ℕ) : ℂ) * charPart α x u v * moduliSum w Q k r x.1 (u.1 * u.2 * v.1 * v.2)
        else 0) * W u v := by
  -- step 1: run `x` over `allPrim`
  have h1 : ∀ q ∈ moduliW Q, (∑ x ∈ primSigma (kCompl q k), ∑ u ∈ pairs N, ∑ v ∈ pairs N,
      (if ((x.1 * kPart q k : ℕ) : ℝ) ≤ Y then smallTerm w Q k α q x u v else 0) * W u v) =
      ∑ x ∈ allPrim ⌊2 * Q⌋₊, ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        if x.1 ∣ kCompl q k then
          (if ((x.1 * kPart q k : ℕ) : ℝ) ≤ Y then smallTerm w Q k α q x u v else 0) * W u v
        else 0 := by
    intro q hq
    rw [primSigma_eq_filter hq, sum_filter]
    refine sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  -- step 2: fibre the moduli by `r = r_k(q)`
  have hmaps : ∀ q ∈ moduliW Q, kPart q k ∈ moduliW Q := fun q hq ↦ by
    have hq0 : q ≠ 0 := by have := (mem_Icc.1 hq).1; omega
    exact mem_Icc.2 ⟨kPart_pos q k, (kPart_le hq0 k).trans (mem_Icc.1 hq).2⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [moduliSum, mul_sum, sum_filter]
  have hq0 : ∀ q ∈ moduliW Q, q ≠ 0 := fun q hq ↦ by have := (mem_Icc.1 hq).1; omega
  have hxs : ∀ q ∈ moduliW Q, x.1 ∣ kCompl q k → x ∈ primSigma (kCompl q k) := fun q hq hd ↦ by
    rw [primSigma_eq_filter hq, mem_filter]; exact ⟨hx, hd⟩
  by_cases hC : ((x.1 * r : ℕ) : ℝ) ≤ Y ∧ orthCond (r * k) u v
  · rw [if_pos hC, sum_mul]
    refine sum_congr rfl fun q hq ↦ ?_
    by_cases hr : kPart q k = r
    · subst hr
      by_cases hd : x.1 ∣ kCompl q k
      · rw [if_pos rfl, if_pos hd, if_pos hC.1, smallTerm_eq w Q (hq0 q hq) α (hxs q hq hd),
          if_pos hC.2]
        by_cases hco : Nat.Coprime (kCompl q k) (u.1 * u.2 * v.1 * v.2)
        · rw [if_pos hco, if_pos ⟨rfl, hd, hco⟩]
        · rw [if_neg hco, if_neg fun h ↦ hco h.2.2]; ring
      · rw [if_pos rfl, if_neg hd, if_neg fun h ↦ hd h.2.1]; ring
    · rw [if_neg hr, if_neg fun h ↦ hr h.1]; ring
  · rw [if_neg hC, zero_mul]
    refine sum_eq_zero fun q hq ↦ ?_
    by_cases hr : kPart q k = r
    · subst hr
      by_cases hd : x.1 ∣ kCompl q k
      · rw [if_pos rfl, if_pos hd]
        by_cases hY : ((x.1 * kPart q k : ℕ) : ℝ) ≤ Y
        · rw [if_pos hY, smallTerm_eq w Q (hq0 q hq) α (hxs q hq hd),
            if_neg fun h ↦ hC ⟨hY, h⟩, zero_mul]
        · rw [if_neg hY, zero_mul]
      · rw [if_pos rfl, if_neg hd]
    · rw [if_neg hr]

open scoped Classical in
/-- **`S_{≤Y}` regrouped**, after the `t`-integral. -/
theorem smoothSumSmall_regroup (w : YWeight) {Q T N Y : ℝ} {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T)
    (α : ℕ × ℕ → ℂ) :
    ((smoothSumP w (k := k) (fun _ ψ ↦ (charSize ψ : ℝ) ≤ Y) Q T N α : ℝ) : ℂ) =
      ∑ x ∈ allPrim ⌊2 * Q⌋₊, ∑ r ∈ moduliW Q, ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        (if ((x.1 * r : ℕ) : ℝ) ≤ Y ∧ orthCond (r * k) u v then
          ((r * k : ℕ) : ℂ) * charPart α x u v * moduliSum w Q k r x.1 (u.1 * u.2 * v.1 * v.2)
        else 0) * wHat w T (logRatio u v) := by
  rw [smoothSumSmall_eq w hk hT α]
  exact sum_small_regroup w Q Y N α fun u v ↦ wHat w T (logRatio u v)

/-- `moduliSum` vanishes unless `r` is `k`-smooth and `(c, kg) = 1`. -/
theorem moduliSum_eq_zero (w : YWeight) (Q : ℝ) {k r c g : ℕ}
    (h : ¬ (Nat.Coprime c (k * g) ∧ ∀ p, p.Prime → p ∣ r → p ∣ k)) :
    moduliSum w Q k r c g = 0 := by
  classical
  refine sum_eq_zero fun q _ ↦ ?_
  rw [if_neg]
  rintro ⟨hr, hc, hg⟩
  apply h
  refine ⟨Nat.Coprime.mul_right ?_ ?_, fun p hp hpr ↦ ?_⟩
  · exact Nat.Coprime.coprime_dvd_left hc (kCompl_coprime q k)
  · exact Nat.Coprime.coprime_dvd_left hc hg
  · rw [← hr] at hpr; exact prime_dvd_of_dvd_kPart hp hpr

open scoped Classical in
/-- **Prop 5.3 for one `(r, c, g)`**: `moduliSum` is the residue term plus the integral on
`Re s = ε`, or zero. -/
theorem moduliSum_eq (w : YWeight) {Q ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hε1 : ε < 1)
    {k r c g : ℕ} (hk : k ≠ 0) (hg : g ≠ 0) (hr0 : r ≠ 0) (hc0 : c ≠ 0) :
    moduliSum w Q k r c g =
      if Nat.Coprime c (k * g) ∧ ∀ p, p.Prime → p ∣ r → p ∣ k then
        (c : ℂ) / (c.totient : ℂ) *
          (mellinW w 1 * ((Q / (r * c) : ℝ) : ℂ) * (eProd 1 * nuFac c 1 * deltaFac c (k * g) 1) +
            1 / (2 * Real.pi) * ∫ y : ℝ, mellinW w (ε + y * Complex.I) *
              ((Q / (r * c) : ℝ) : ℂ) ^ (ε + y * Complex.I) *
                zCont c (k * g) (ε + y * Complex.I))
      else 0 := by
  split_ifs with h
  · exact sum_moduli_eq_shift w hQ hε hε1 hk hg hr0 h.2 hc0 h.1
  · exact moduliSum_eq_zero w Q h

end Young.Hybrid
