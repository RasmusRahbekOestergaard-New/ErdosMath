/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SInftyDual
import Young.Hybrid.ModuliSeries
import Young.Hybrid.Prop53Regroup

/-!
# Primitive reduction of the `r`-sum in `O₊` (blueprint, Prop. 5.5, Steps 6–7)

For one pair `m₁ > m₂` (with `D = m₁ − m₂`) the detected `r`-sum of `O₊` is
`∑_r φ(dkr)⁻¹ ∑_{χ mod dkr} χ(m₁) \bar χ(m₂) W(r)`, `W(r) = w(D/(krQ)) (D/kr) k`.

Write `K = kg`, `r = r₀ r₁` with `r₀ = r_K` `K`-smooth and `(r₁, K) = 1`. Then
* the character sum factors as `1[dkr₀] · 1[r₁]` (`charSum_split`), where
  `1[ℓ] = 1[(m₂, ℓ) = 1, m₁ ≡ m₂ (ℓ)]` (`indC`);
* `1[r₁]` is detected by the primitive characters `χ*` of conductor `c ∣ r₁` (`indC_eq_prim`);
* for fixed `r₀` and `χ*`, the sum over `r₁ = cs` is the `Z_{c, KM}` series with the dual
  weight, `M = m₁m₂` (`sum_r_eq_tsum`).

The result is `sum_r_prim_eq`.
-/

open Finset ArithmeticFunction
open scoped ComplexConjugate

namespace Young.Hybrid

/-- The modulus weight `W(r) = w(D/(krQ)) (D/kr) k`. -/
noncomputable def wInf (w : YWeight) (Q D : ℝ) (k r : ℕ) : ℂ :=
  (w.w (D / (k * r) / Q) : ℂ) * ((D / (k * r) * k : ℝ) : ℂ)

/-- `1[(m₂, ℓ) = 1, m₁ ≡ m₂ (mod ℓ)]`. -/
noncomputable def indC (m₁ m₂ ℓ : ℕ) : ℂ :=
  if Nat.Coprime m₂ ℓ ∧ (m₁ : ZMod ℓ) = m₂ then 1 else 0

theorem totient_ne_zero_complex {n : ℕ} (hn : n ≠ 0) : (n.totient : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn)).ne'

theorem char_eq_indC {ℓ : ℕ} (hℓ : ℓ ≠ 0) (m₁ m₂ : ℕ) :
    (ℓ.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ ℓ, χ m₁ * conj (χ m₂) = indC m₁ m₂ ℓ := by
  have : NeZero ℓ := ⟨hℓ⟩
  rw [sum_char_mul_conj]
  unfold indC
  split_ifs
  · exact inv_mul_cancel₀ (totient_ne_zero_complex hℓ)
  · exact mul_zero _

theorem indC_mul {m₁ m₂ a b : ℕ} (hab : Nat.Coprime a b) :
    indC m₁ m₂ (a * b) = indC m₁ m₂ a * indC m₁ m₂ b := by
  unfold indC
  have h : (Nat.Coprime m₂ (a * b) ∧ (m₁ : ZMod (a * b)) = m₂) ↔
      (Nat.Coprime m₂ a ∧ (m₁ : ZMod a) = m₂) ∧ (Nat.Coprime m₂ b ∧ (m₁ : ZMod b) = m₂) := by
    simp only [ZMod.natCast_eq_natCast_iff, Nat.coprime_mul_iff_right,
      ← Nat.modEq_and_modEq_iff_modEq_mul hab]
    tauto
  by_cases hA : Nat.Coprime m₂ a ∧ (m₁ : ZMod a) = m₂
  · by_cases hB : Nat.Coprime m₂ b ∧ (m₁ : ZMod b) = m₂
    · rw [if_pos (h.2 ⟨hA, hB⟩), if_pos hA, if_pos hB, mul_one]
    · rw [if_neg (fun h' ↦ hB (h.1 h').2), if_pos hA, if_neg hB, mul_zero]
  · rw [if_neg (fun h' ↦ hA (h.1 h').1), if_neg hA, zero_mul]

theorem indC_eq_prim {r : ℕ} (hr : r ≠ 0) (m₁ m₂ : ℕ) :
    indC m₁ m₂ r = (r.totient : ℂ)⁻¹ *
      ∑ x ∈ primSigma r, (if Nat.Coprime (m₁ * m₂) r then x.2 m₁ * conj (x.2 m₂) else 0) := by
  have : NeZero r := ⟨hr⟩
  rw [sum_primitive_mul_conj]
  unfold indC
  split_ifs
  · exact (inv_mul_cancel₀ (totient_ne_zero_complex hr)).symm
  · exact (mul_zero _).symm

/-- **The character sum factors** along `r = r_K · r'`, `K = kg`, for `d ∣ g`. -/
theorem charSum_split {d k g r : ℕ} (hd : d ∣ g) (hg : g ≠ 0) (hk : k ≠ 0) (hr : r ≠ 0)
    (m₁ m₂ : ℕ) :
    ((d * k * r).totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ (d * k * r), χ m₁ * conj (χ m₂) =
      indC m₁ m₂ (d * k * kPart r (k * g)) * indC m₁ m₂ (kCompl r (k * g)) := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hg (Nat.eq_zero_of_zero_dvd hd)
  rw [char_eq_indC (mul_ne_zero (mul_ne_zero hd0 hk) hr)]
  have e : d * k * r = d * k * kPart r (k * g) * kCompl r (k * g) := by
    rw [mul_assoc (d * k), kPart_mul_kCompl hr]
  rw [e, indC_mul]
  have hc := kCompl_coprime r (k * g)
  refine Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_
  · exact Nat.Coprime.coprime_dvd_left (hd.trans (Dvd.intro_left k rfl)) hc.symm
  · exact Nat.Coprime.coprime_dvd_left (Dvd.intro g rfl) hc.symm
  · exact coprime_of_primes_dvd (kPart_primes r (k * g)) hc

open scoped Classical in
/-- **The sum over `r₁ = cs` as a `Z_{c, KM}` series with the dual weight.** For `r₀`
`K`-smooth, `(c, KM) = 1` and `B ≥ 4D/(kQ)`, with `a = D/(k r₀ c Q)`:
`∑_{r : r_K = r₀, c ∣ r', (r', M) = 1} W(r)/φ(r') = (Qk/(4a))/φ(c) ∑_s zCoef_{c,KM}(s) w^♯(s/(2a))`. -/
theorem sum_r_eq_tsum (w : YWeight) {Q D : ℝ} (hQ : 0 < Q) (hD : 0 < D) {k K M r₀ c B : ℕ}
    (hk : k ≠ 0) (hr₀0 : r₀ ≠ 0) (hr₀ : ∀ p, p.Prime → p ∣ r₀ → p ∣ K) (hc0 : c ≠ 0)
    (hcd : Nat.Coprime c (K * M)) (hB : 4 * D / (k * Q) ≤ B) :
    ∑ r ∈ Icc 1 B, (if kPart r K = r₀ ∧ c ∣ kCompl r K ∧ Nat.Coprime (kCompl r K) M then
        wInf w Q D k r * ((kCompl r K).totient : ℂ)⁻¹ else 0) =
      ((Q * k / (4 * (D / (k * r₀ * c * Q))) : ℝ) : ℂ) / (c.totient : ℂ) *
        ∑' s : ℕ, zCoef c (K * M) s * (wDual w).w (s / (2 * (D / (k * r₀ * c * Q)))) := by
  set a := D / (k * r₀ * c * Q) with ha_def
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hr₀' : (0 : ℝ) < r₀ := by exact_mod_cast Nat.pos_of_ne_zero hr₀0
  have hc' : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have ha : 0 < a := by positivity
  have h4a : 4 * a ≤ 4 * D / (k * Q) := by
    rw [ha_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 : ℝ) ≤ r₀ * c := by
      have : 1 ≤ r₀ * c := Nat.one_le_iff_ne_zero.2 (mul_ne_zero hr₀0 hc0)
      exact_mod_cast this
    have hD4 : 0 ≤ 4 * D * (k * Q) := by positivity
    nlinarith
  -- the value at `r = r₀ c s`
  have hval : ∀ s : ℕ, s ≠ 0 → Nat.Coprime s (K * M) →
      (if kPart (r₀ * c * s) K = r₀ ∧ c ∣ kCompl (r₀ * c * s) K ∧
          Nat.Coprime (kCompl (r₀ * c * s) K) M then
        wInf w Q D k (r₀ * c * s) * ((kCompl (r₀ * c * s) K).totient : ℂ)⁻¹ else 0) =
        ((Q * k / (4 * a) : ℝ) : ℂ) / (c.totient : ℂ) *
          (zCoef c (K * M) s * (wDual w).w (s / (2 * a))) := by
    intro s hs hsd
    have hcs0 : c * s ≠ 0 := mul_ne_zero hc0 hs
    have hcsK : Nat.Coprime (c * s) K :=
      Nat.Coprime.mul_left (Nat.Coprime.coprime_mul_right_right hcd)
        (Nat.Coprime.coprime_mul_right_right hsd)
    have hcsM : Nat.Coprime (c * s) M :=
      Nat.Coprime.mul_left (Nat.Coprime.coprime_mul_left_right hcd)
        (Nat.Coprime.coprime_mul_left_right hsd)
    rw [mul_assoc r₀ c s, kPart_mul_eq hr₀0 hcs0 hr₀ hcsK, kCompl_mul_eq hr₀0 hcs0 hr₀ hcsK,
      if_pos ⟨rfl, dvd_mul_right c s, hcsM⟩]
    have hs' : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs
    have hW : wInf w Q D k (r₀ * (c * s)) =
        ((Q * k * s * ((wDual w).w (s / (2 * a)) / (4 * a)) : ℝ) : ℂ) := by
      rw [← w_div_mul_eq_dual w ha hs']
      unfold wInf
      have e1 : D / (k * ((r₀ * (c * s) : ℕ) : ℝ)) / Q = a / s := by
        rw [ha_def]; push_cast; field_simp
      have e2 : D / (k * ((r₀ * (c * s) : ℕ) : ℝ)) * k = Q * k * s * (a / s ^ 2) := by
        rw [ha_def]; push_cast; field_simp
      rw [e1, e2]
      push_cast
      ring
    have hz := mul_zCoef_eq hc0 hs hsd
    have hφ : (((c * s).totient : ℕ) : ℂ)⁻¹ =
        (c : ℂ) / (c.totient : ℂ) * zCoef c (K * M) s / ((c * s : ℕ) : ℂ) := by
      rw [hz]
      have : ((c * s : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hcs0
      field_simp
    rw [hW, hφ]
    have hc0' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
    have hs0' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
    have ha0' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hφc := totient_ne_zero_complex hc0
    push_cast
    field_simp
  rw [tsum_eq_sum (s := Icc 1 B) fun s hs ↦ ?_, mul_sum]
  swap
  · rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simp
    · have hsB : (B : ℝ) < s := by
        have : B < s := by
          by_contra h; push Not at h
          exact hs (mem_Icc.2 ⟨hs0, h⟩)
        exact_mod_cast this
      have : (s : ℝ) / (2 * a) ∉ Set.Ioo (1 / 4 : ℝ) 2 := fun h ↦ by
        have h2 := h.2
        rw [div_lt_iff₀ (by positivity)] at h2
        linarith
      rw [w_eq_zero_of_notMem (wDual w) this]; simp
  symm
  refine sum_bij_ne_zero (fun s _ _ ↦ r₀ * c * s) ?_ ?_ ?_ ?_
  · intro s hs hne
    have hs1 := (mem_Icc.1 hs).1
    have hw : (wDual w).w (s / (2 * a)) ≠ 0 := fun h ↦ hne (by simp [h])
    have h2 := ((wDual w).supp _ hw).2
    rw [div_lt_iff₀ (by positivity)] at h2
    refine mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero hr₀0 hc0) (by omega)),
      ?_⟩
    have : ((r₀ * c * s : ℕ) : ℝ) ≤ B := by
      have e : ((r₀ * c * s : ℕ) : ℝ) = r₀ * c * s := by push_cast; ring
      rw [e]
      have : (r₀ : ℝ) * c * s < r₀ * c * (2 * (2 * a)) := by
        have : (0 : ℝ) < r₀ * c := by positivity
        nlinarith
      have e4 : (r₀ : ℝ) * c * (2 * (2 * a)) = 4 * D / (k * Q) := by
        rw [ha_def]; field_simp; ring
      linarith
    exact_mod_cast this
  · intro s₁ _ _ s₂ _ _ h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero hr₀0 hc0)) h
  · intro r hr hne
    have hr0 : r ≠ 0 := by have := (mem_Icc.1 hr).1; omega
    have hcond : kPart r K = r₀ ∧ c ∣ kCompl r K ∧ Nat.Coprime (kCompl r K) M := by
      by_contra h; exact hne (if_neg h)
    obtain ⟨h1, ⟨m, hm⟩, h3⟩ := hcond
    have hre : r = r₀ * c * m := by
      rw [← kPart_mul_kCompl hr0 K, h1, hm, mul_assoc]
    have hm0 : m ≠ 0 := by rintro rfl; simp at hre; omega
    have hmd : Nat.Coprime m (K * M) := by
      have hk' : Nat.Coprime m K :=
        Nat.Coprime.coprime_dvd_left (Dvd.intro_left c hm.symm) (kCompl_coprime r K)
      have hM' : Nat.Coprime m M := Nat.Coprime.coprime_dvd_left (Dvd.intro_left c hm.symm) h3
      exact Nat.Coprime.mul_right hk' hM'
    have hmB : m ∈ Icc 1 B := by
      refine mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hm0, le_trans ?_ (mem_Icc.1 hr).2⟩
      rw [hre]; exact Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero (mul_ne_zero hr₀0 hc0))
    refine ⟨m, hmB, ?_, hre.symm⟩
    rw [← hval m hm0 hmd, ← hre]; exact hne
  · intro s _ hne
    have hs0 : s ≠ 0 := by rintro rfl; simp at hne
    have hsd : Nat.Coprime s (K * M) := by
      by_contra h; exact hne (by rw [zCoef_eq_zero hcd h]; simp)
    exact (hval s hs0 hsd).symm

theorem primSigma_subset_allPrim {r B : ℕ} (hr : r ≠ 0) (hrB : r ≤ B) :
    primSigma r ⊆ allPrim B := by
  intro x hx
  obtain ⟨⟨h1, -⟩, h2⟩ := mem_primSigma.1 hx
  exact mem_allPrim.2 ⟨⟨Nat.pos_of_dvd_of_pos h1 (Nat.pos_of_ne_zero hr),
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) h1).trans hrB⟩, h2⟩

theorem kPart_le' {r : ℕ} (hr : r ≠ 0) (K : ℕ) : kPart r K ≤ r :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hr) ⟨_, (kPart_mul_kCompl hr K).symm⟩

open scoped Classical in
/-- **The detected `r`-sum after the primitive reduction.** For `m₂ < m₁`, `D = m₁ − m₂`,
`d ∣ g`, `K = kg`, `M = m₁m₂` and `B ≥ 4D/(kQ)`, with `a = D/(k r₀ c Q)` for `c = cond(χ*)`:
`∑_{r ≤ B} φ(dkr)⁻¹ ∑_{χ mod dkr} χ(m₁)\bar χ(m₂) W(r) =
  ∑_{r₀ ≤ B, K-smooth} ∑_{χ*, (c, KM) = 1} 1[dkr₀] χ*(m₁)\bar χ*(m₂)
    (Qk/(4a))/φ(c) ∑_s zCoef_{c,KM}(s) w^♯(s/(2a))`. -/
theorem sum_r_prim_eq (w : YWeight) {Q : ℝ} (hQ : 0 < Q) {d k g B m₁ m₂ : ℕ} (hd : d ∣ g)
    (hg : g ≠ 0) (hk : k ≠ 0) (hm : m₂ < m₁)
    (hB : 4 * ((m₁ - m₂ : ℕ) : ℝ) / (k * Q) ≤ B) :
    ∑ r ∈ Icc 1 B, ((d * k * r).totient : ℂ)⁻¹ *
        (∑ χ : DirichletCharacter ℂ (d * k * r), χ m₁ * conj (χ m₂)) *
        wInf w Q ((m₁ - m₂ : ℕ) : ℝ) k r =
      ∑ r₀ ∈ Icc 1 B, ∑ x ∈ allPrim B,
        if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧ Nat.Coprime x.1 (k * g * (m₁ * m₂)) then
          indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) *
            (((Q * k / (4 * (((m₁ - m₂ : ℕ) : ℝ) / (k * r₀ * x.1 * Q))) : ℝ) : ℂ) /
              (x.1.totient : ℂ) *
              ∑' s : ℕ, zCoef x.1 (k * g * (m₁ * m₂)) s *
                (wDual w).w (s / (2 * (((m₁ - m₂ : ℕ) : ℝ) / (k * r₀ * x.1 * Q)))))
        else 0 := by
  set K := k * g
  set M := m₁ * m₂
  set D : ℝ := ((m₁ - m₂ : ℕ) : ℝ)
  have hD : 0 < D := by
    exact Nat.cast_pos.2 (by omega)
  -- the summand, per `r`
  have per : ∀ r ∈ Icc 1 B, ((d * k * r).totient : ℂ)⁻¹ *
      (∑ χ : DirichletCharacter ℂ (d * k * r), χ m₁ * conj (χ m₂)) * wInf w Q D k r =
      ∑ r₀ ∈ Icc 1 B, ∑ x ∈ allPrim B,
        if kPart r K = r₀ ∧ x.1 ∣ kCompl r K ∧ Nat.Coprime (kCompl r K) M then
          indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) *
            (wInf w Q D k r * ((kCompl r K).totient : ℂ)⁻¹)
        else 0 := by
    intro r hr
    have hr0 : r ≠ 0 := by have := (mem_Icc.1 hr).1; omega
    have hrB := (mem_Icc.1 hr).2
    rw [charSum_split hd hg hk hr0, indC_eq_prim (kCompl_ne_zero hr0 K)]
    rw [sum_eq_single (kPart r K)]
    · rw [← sum_subset (primSigma_subset_allPrim (kCompl_ne_zero hr0 K)
        ((Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) (kCompl_dvd hr0 K)).trans hrB))]
      · rw [mul_sum, mul_sum, sum_mul]
        refine sum_congr rfl fun x hx ↦ ?_
        have hx1 : x.1 ∣ kCompl r K := ((mem_primSigma.1 hx).1).1
        by_cases hc : Nat.Coprime (kCompl r K) M
        · rw [if_pos (Nat.coprime_comm.1 hc), if_pos ⟨rfl, hx1, hc⟩]
          ring
        · rw [if_neg (fun h ↦ hc (Nat.coprime_comm.1 h)), if_neg (fun h ↦ hc h.2.2)]
          ring
      · intro x hx hx'
        rw [if_neg]
        rintro ⟨-, h1, -⟩
        exact hx' (mem_primSigma.2 ⟨⟨h1, kCompl_ne_zero hr0 K⟩, (mem_allPrim.1 hx).2⟩)
    · intro r₀ _ hne
      exact sum_eq_zero fun x _ ↦ if_neg fun h ↦ hne h.1.symm
    · intro hn
      exact absurd (mem_Icc.2 ⟨kPart_pos r K, (kPart_le' hr0 K).trans hrB⟩) hn
  rw [sum_congr rfl per, sum_comm]
  refine sum_congr rfl fun r₀ hr₀ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  have hr₀0 : r₀ ≠ 0 := by have := (mem_Icc.1 hr₀).1; omega
  have hx0 : x.1 ≠ 0 := by have := (mem_allPrim.1 hx).1.1; omega
  have hfac : ∀ r ∈ Icc 1 B,
      (if kPart r K = r₀ ∧ x.1 ∣ kCompl r K ∧ Nat.Coprime (kCompl r K) M then
        indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) *
          (wInf w Q D k r * ((kCompl r K).totient : ℂ)⁻¹) else 0) =
      indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) *
        (if kPart r K = r₀ ∧ x.1 ∣ kCompl r K ∧ Nat.Coprime (kCompl r K) M then
          wInf w Q D k r * ((kCompl r K).totient : ℂ)⁻¹ else 0) := fun r _ ↦ by
    split_ifs <;> ring
  rw [sum_congr rfl hfac, ← mul_sum]
  split_ifs with hcond
  · rw [sum_r_eq_tsum w hQ hD hk hr₀0 hcond.1 hx0 hcond.2 hB]
  · rw [sum_eq_zero, mul_zero]
    intro r hr
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    apply hcond
    have hr0 : r ≠ 0 := by have := (mem_Icc.1 hr).1; omega
    refine ⟨fun p hp hpr ↦ ?_, Nat.Coprime.mul_right ?_ ?_⟩
    · rw [← h1] at hpr; exact kPart_primes r K p hp hpr
    · exact Nat.Coprime.coprime_dvd_left h2 (kCompl_coprime r K)
    · exact Nat.Coprime.coprime_dvd_left h2 h3

open Complex in
/-- **The Mellin shift for the `r₁`-series** (Lemma 5.1 with the dual weight). With `X = 2a`,
`(Qk/(4a))/φ(c) ∑_s zCoef_{c,d}(s) w^♯(s/X)` is
`φ(c)⁻¹ (Qk/2) [w̃^♯(1) P(1) ν_c(1) δ_d(1) + (1/2π) ∫ w̃^♯(ε+iy) X^{ε+iy-1} Z_{c,d}(ε+iy) dy]`.
The residue term does not depend on `a`, so it does not see `D`. -/
theorem tsum_dual_eq (w : YWeight) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hε1 : ε < 1) {c d : ℕ}
    (hc : c ≠ 0) (hd : d ≠ 0) (Q k : ℝ) :
    ((Q * k / (4 * a) : ℝ) : ℂ) / (c.totient : ℂ) *
        ∑' s : ℕ, zCoef c d s * (wDual w).w (s / (2 * a)) =
      (c.totient : ℂ)⁻¹ * (((Q * k / 2 : ℝ) : ℂ) *
        (mellinW (wDual w) 1 * (eProd 1 * nuFac c 1 * deltaFac c d 1) +
          1 / (2 * Real.pi) * ∫ y : ℝ, mellinW (wDual w) (ε + y * I) *
            ((2 * a : ℝ) : ℂ) ^ (ε + y * I - 1) * zCont c d (ε + y * I))) := by
  have hX : (0 : ℝ) < 2 * a := by positivity
  rw [(mellin_shift_zCont (wDual w) hX hε hε1 hc hd).tsum_eq]
  have hX0 : ((2 * a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hpt : ∀ y : ℝ, mellinW (wDual w) (ε + y * I) * ((2 * a : ℝ) : ℂ) ^ (ε + y * I - 1) *
      zCont c d (ε + y * I) = ((2 * a : ℝ) : ℂ)⁻¹ * (mellinW (wDual w) (ε + y * I) *
        ((2 * a : ℝ) : ℂ) ^ (ε + y * I) * zCont c d (ε + y * I)) := fun y ↦ by
    rw [Complex.cpow_sub _ _ hX0, Complex.cpow_one]
    field_simp
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul]
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hφ := totient_ne_zero_complex hc
  generalize (∫ y : ℝ, mellinW (wDual w) (ε + y * I) * ((2 * a : ℝ) : ℂ) ^ (ε + y * I) *
    zCont c d (ε + y * I)) = J
  push_cast
  field_simp
  ring

end Young.Hybrid
