/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SInftyKernel
import Young.Hybrid.SInftyReduce
import Young.Hybrid.Prop53Final

/-!
# The near pieces of `H_∞` in kernel form (blueprint, Prop. 5.5 Step 8)

Fix `d, j, r₀` (with `r₀` `kg`-smooth), the character `x = (c, χ)` and the `m₂`-range
`ω₀(2m₂/2^i)`. The `(u, v)`-summand of `H_∞` is then
`Σ_S ∏_S f_p(s) · κ(c) · 1[orth] A^S_uχ \bar{A'^S_vχ} ŵ_T(L) fSep(ptSep(M, V, m₁, m₂))` with
`M = 2^i/2`, `V = 2^j/2` and the `c`-weight
`κ(c) = 1[(c, kg) = 1, r₀c ≤ 4·2^j/(kQ)] φ(c)⁻¹ (Qk/2) (2/(kr₀cQ))^{s−1} ν_c(s) V^{s−1}`
(`near_summand_eq`).
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid

open scoped Classical in
/-- The `c`-weight of the near pieces. -/
noncomputable def kappaInf (Q ε : ℝ) (k g r₀ j : ℕ) (t : ℝ) (c : ℕ) : ℂ :=
  if Nat.Coprime c (k * g) ∧ ((r₀ * c : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
    ((c.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ)) *
      ((((2 / (k * r₀ * c * Q) : ℝ) : ℂ) ^ ((ε : ℂ) + t * I - 1) * nuFac c (ε + t * I)) *
        ((((2 : ℝ) ^ j / 2 : ℝ) : ℂ) ^ ((ε : ℂ) + t * I - 1)))
  else 0

open scoped Classical in
theorem indC_eq_orth (ℓ : ℕ) (u v : ℕ × ℕ) :
    indC (u.1 * v.2) (v.1 * u.2) ℓ = if orthCond ℓ u v then 1 else 0 := by
  unfold indC orthCond
  split_ifs <;> rfl

theorem charPart_eq_cross (α : ℕ × ℕ → ℂ) (x : Σ j : ℕ, DirichletCharacter ℂ j) (u v : ℕ × ℕ) :
    α u * conj (α v) * (x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ))) =
      charPart α x u v := by
  unfold charPart
  push_cast
  simp only [map_mul, Complex.conj_conj]
  ring

open scoped Classical in
/-- **The near summand in kernel form.** -/
theorem near_summand_eq (w : YWeight) {Q T ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) {k g d r₀ : ℕ}
    (hk : k ≠ 0) (hg : g ≠ 0) (hr₀ : 0 < r₀) (hsm : ∀ p, p.Prime → p ∣ r₀ → p ∣ k * g)
    (A : ℕ × ℕ → ℂ) {N : ℝ} {u v : ℕ × ℕ} (hu : u ∈ pairs N) (hv : v ∈ pairs N)
    (x : Σ j : ℕ, DirichletCharacter ℂ j) (i j : ℕ) (t : ℝ) :
    A u * conj (A v) *
        ((if v.1 * u.2 < u.1 * v.2 then
            wHat w T (Real.log ((u.1 * v.2 : ℕ) : ℝ) - Real.log ((v.1 * u.2 : ℕ) : ℝ)) else 0) *
          (if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧
              Nat.Coprime x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) ∧
              ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
            indC (u.1 * v.2) (v.1 * u.2) (d * k * r₀) *
              (x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ))) *
              (omega0 (2 * ((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / 2 ^ j) : ℂ) *
              ((x.1.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ)) *
              lineInf (2 * (((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / (k * r₀ * x.1 * Q))) ε x.1
                (k * g * ((u.1 * v.2) * (v.1 * u.2))) t
          else 0)) * (omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) : ℂ) =
      ∑ S ∈ (primeBox (k * g) N).powerset, (∏ p ∈ S, sepF (ε + t * I) p) *
        (kappaInf Q ε k g r₀ j t x.1 *
          (if orthCond (d * k * r₀) u v then
            twist (sepCoeff A (k * g) S (ε + t * I)) x u *
              conj (twist (sepCoeff' A (k * g) S (ε + t * I)) x v) * wHat w T (logRatio u v) *
              fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) (ε + t * I)
                (ptSep (2 ^ i / 2) (2 ^ j / 2) (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ))
          else 0)) := by
  obtain ⟨hu1, hu2, -⟩ := mem_pairs hu
  obtain ⟨hv1, hv2, -⟩ := mem_pairs hv
  set s : ℂ := (ε : ℂ) + t * I with hsdef
  have hs : 0 < s.re := by simpa [hsdef] using hε
  have hkg : k * g ≠ 0 := mul_ne_zero hk hg
  have hm₁ : 0 < u.1 * v.2 := Nat.mul_pos hu1 hv2
  have hm₂ : 0 < v.1 * u.2 := Nat.mul_pos hv1 hu2
  have hprod : k * g * ((u.1 * v.2) * (v.1 * u.2)) = k * g * (u.1 * u.2 * v.1 * v.2) := by ring
  have hδ := charPart_delta_eq A hkg hu hv x hs
  have hker := kernel_eq_fSep s hm₁ hm₂ i j
  rw [hprod]
  unfold kappaInf
  by_cases hc : Nat.Coprime x.1 (k * g) ∧ ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q)
  swap
  · -- both sides vanish
    rw [if_neg hc]
    have h0 : ¬ ((∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧
        Nat.Coprime x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) ∧
        ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q)) := fun h ↦
      hc ⟨Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) h.2.1, h.2.2⟩
    rw [if_neg h0]
    simp
  rw [if_pos hc]
  set m₁ : ℕ := u.1 * v.2 with hm₁def
  set m₂ : ℕ := v.1 * u.2 with hm₂def
  set D : ℕ := m₁ - m₂ with hDdef
  set δ := deltaFac x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) s with hδdef
  set Ωi : ℂ := (omega0 (2 * (m₂ : ℝ) / 2 ^ i) : ℂ) with hΩi
  set Ωj : ℂ := (omega0 (2 * (D : ℝ) / 2 ^ j) : ℂ) with hΩj
  set φQ : ℂ := (x.1.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ) with hφQ
  set ν := nuFac x.1 (ε + t * I) with hν
  set P2 : ℂ := (((2 / (k * r₀ * x.1 * Q) : ℝ) : ℂ) ^ ((ε : ℂ) + t * I - 1)) with hP2
  set VV : ℂ := ((((2 : ℝ) ^ j / 2 : ℝ) : ℂ) ^ ((ε : ℂ) + t * I - 1)) with hVV
  set fS := fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) (ε + t * I)
    (ptSep (2 ^ i / 2) (2 ^ j / 2) (m₁ : ℕ) (m₂ : ℕ)) with hfS
  set XX : ℂ := ((2 * ((D : ℝ) / (k * r₀ * x.1 * Q)) : ℝ) : ℂ) ^ ((ε : ℂ) + t * I - 1) with hXX
  set Wh : ℂ := if m₂ < m₁ then wHat w T (Real.log (m₁ : ℝ) - Real.log (m₂ : ℝ)) else 0 with hWh
  -- factor out the character part
  have e1 : A u * conj (A v) *
      (Wh * (if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧
          Nat.Coprime x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) ∧
          ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
        indC m₁ m₂ (d * k * r₀) * (x.2 m₁ * conj (x.2 m₂)) * Ωj * φQ *
          lineInf (2 * ((D : ℝ) / (k * r₀ * x.1 * Q))) ε x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) t
        else 0)) * Ωi =
      (if Nat.Coprime x.1 (k * g * (u.1 * u.2 * v.1 * v.2)) then charPart A x u v * δ else 0) *
        (indC m₁ m₂ (d * k * r₀) * Wh * Ωj * φQ * XX * ν * Ωi) := by
    by_cases hcop : Nat.Coprime x.1 (k * g * (u.1 * u.2 * v.1 * v.2))
    · rw [if_pos ⟨hsm, hcop, hc.2⟩, if_pos hcop]
      unfold lineInf
      rw [← charPart_eq_cross]
      simp only [hm₁def, hm₂def, hXX, hν, hδdef, hsdef]
      ring
    · rw [if_neg (fun h ↦ hcop h.2.1), if_neg hcop]
      ring
  rw [e1, hδ, if_pos hc.1, sum_mul]
  refine sum_congr rfl fun S _ ↦ ?_
  have hV : (0 : ℝ) < 2 ^ j / 2 := by positivity
  have hVV0 : VV ≠ 0 := by
    rw [hVV]
    exact Complex.cpow_ne_zero_iff.2 (Or.inl (by exact_mod_cast hV.ne'))
  by_cases hm : m₂ < m₁
  · have hD0 : (0 : ℝ) < D := by
      rw [hDdef, Nat.cast_pos]; omega
    have hsplit : XX = ((D : ℝ) : ℂ) ^ ((ε : ℂ) + t * I - 1) * P2 := by
      rw [hXX, hP2, ← Complex.mul_cpow_ofReal_nonneg hD0.le (by positivity)]
      congr 1
      push_cast
      ring
    have hk' := hker
    rw [if_pos hm] at hk'
    rw [hWh, if_pos hm, hsplit]
    have hW : wHat w T (Real.log (m₁ : ℝ) - Real.log (m₂ : ℝ)) = wHat w T (logRatio u v) := rfl
    rw [hW, indC_eq_orth]
    split_ifs
    · simp only [hΩi, hΩj, hVV, hfS, hφQ, hP2, hν] at hk' ⊢
      linear_combination (∏ p ∈ S, sepF (↑ε + ↑t * I) p) *
        (twist (sepCoeff A (k * g) S (↑ε + ↑t * I)) x u *
          conj (twist (sepCoeff' A (k * g) S (↑ε + ↑t * I)) x v)) * wHat w T (logRatio u v) *
        ((x.1.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ)) *
        (((2 / (k * r₀ * x.1 * Q) : ℝ) : ℂ) ^ ((ε : ℂ) + t * I - 1)) *
        nuFac x.1 (ε + t * I) * hk'
    · ring
  · have hk' := hker
    rw [if_neg hm, mul_zero] at hk'
    have hf0 : fS = 0 := by
      rcases mul_eq_zero.1 hk'.symm with h | h
      · exact absurd h hVV0
      · exact h
    rw [hWh, if_neg hm, hf0]
    split_ifs <;> ring

theorem coprime_level_of {c k g d r₀ : ℕ} (hc : Nat.Coprime c (k * g)) (hd : d ∣ g)
    (hsm : ∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) : Nat.Coprime c (d * k * r₀) := by
  have hck : Nat.Coprime c k := Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hc
  have hcd : Nat.Coprime c d :=
    Nat.Coprime.coprime_dvd_right (hd.trans (dvd_mul_left _ _)) hc
  have hcr : Nat.Coprime c r₀ := by
    have := coprime_mul_of_smooth hc hsm
    exact Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) this
  exact Nat.Coprime.mul_right (Nat.Coprime.mul_right hcd hck) hcr

open scoped Classical in
theorem kappaInf_ne_zero {Q ε : ℝ} {k g r₀ j : ℕ} {t : ℝ} {c : ℕ}
    (h : kappaInf Q ε k g r₀ j t c ≠ 0) :
    Nat.Coprime c (k * g) ∧ ((r₀ * c : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) := by
  unfold kappaInf at h
  by_contra h'
  exact h (if_neg h')

open scoped Classical in
/-- **The near piece, summed over `x` and `(u, v)`, in kernel form.** -/
theorem near_piece_eq (w : YWeight) {Q T ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) {k g d r₀ : ℕ}
    (hk : k ≠ 0) (hg : g ≠ 0) (hr₀ : 0 < r₀) (hsm : ∀ p, p.Prime → p ∣ r₀ → p ∣ k * g)
    (A : ℕ × ℕ → ℂ) (N : ℝ) (B₀ i j : ℕ) (t : ℝ) :
    ∑ x ∈ allPrim B₀, ∑ u ∈ pairs N, ∑ v ∈ pairs N,
      A u * conj (A v) *
        ((if v.1 * u.2 < u.1 * v.2 then
            wHat w T (Real.log ((u.1 * v.2 : ℕ) : ℝ) - Real.log ((v.1 * u.2 : ℕ) : ℝ)) else 0) *
          (if (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧
              Nat.Coprime x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) ∧
              ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) then
            indC (u.1 * v.2) (v.1 * u.2) (d * k * r₀) *
              (x.2 (u.1 * v.2 : ℕ) * conj (x.2 (v.1 * u.2 : ℕ))) *
              (omega0 (2 * ((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / 2 ^ j) : ℂ) *
              ((x.1.totient : ℂ)⁻¹ * ((Q * k / 2 : ℝ) : ℂ)) *
              lineInf (2 * (((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / (k * r₀ * x.1 * Q))) ε x.1
                (k * g * ((u.1 * v.2) * (v.1 * u.2))) t
          else 0)) * (omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) : ℂ) =
      ∑ S ∈ (primeBox (k * g) N).powerset, (∏ p ∈ S, sepF (ε + t * I) p) *
        ∑ x ∈ allPrim B₀, kappaInf Q ε k g r₀ j t x.1 * ∑ u ∈ pairs N, ∑ v ∈ pairs N,
          (if orthCond (d * k * r₀) u v then
            twist (sepCoeff A (k * g) S (ε + t * I)) x u *
              conj (twist (sepCoeff' A (k * g) S (ε + t * I)) x v) * wHat w T (logRatio u v) *
              fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) (ε + t * I)
                (ptSep (2 ^ i / 2) (2 ^ j / 2) (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ))
          else 0) := by
  rw [sum_congr rfl fun x _ ↦ sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦
    near_summand_eq w hQ hε (T := T) (d := d) hk hg hr₀ hsm A hu hv x i j t]
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]; enter [2, x]; rw [sum_comm]; enter [2, u]; rw [sum_comm]

open scoped Classical in
/-- **The near piece bound.** With `ℓ = dkr₀`, `M = 2^i/2`, `V = 2^j/2`, `L = min(V/M, 1)`,
`|κ| ≤ K_κ`, `Δ(2^b, ℓ, 2s', N) ≤ D` for all `b` and `s' ≥ max(4T, 2π/L)`, and the separation
bound `Σ_S |∏_S f_p| (‖A^S‖² + ‖A'^S‖²) ≤ K₃ ‖A‖²`, the near piece is at most
`(⌈log₂ M_c⌉ + 1) φ(ℓ)⁻¹ K_κ C (1+|s|)^4 B T L D · K₃ ‖A‖²`. -/
theorem exists_near_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : YWeight) (T Bw : ℝ), 0 < T →
    (∀ x, w.w x ≤ Bw) → ∀ (Q ε : ℝ), 0 < ε → ε ≤ 2 → ∀ (k g d r₀ : ℕ), k ≠ 0 → d ∣ g → g ≠ 0 →
    (∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) → 0 < d * k * r₀ →
    ∀ (A : ℕ × ℕ → ℂ) (N : ℝ) (B₀ i j Mc : ℕ) (t : ℝ), Mc ≤ B₀ →
    (∀ c : ℕ, ((r₀ * c : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) → c ≤ Mc) →
    ∀ Kκ : ℝ, (∀ c, ‖kappaInf Q ε k g r₀ j t c‖ ≤ Kκ) →
    ∀ sb D : ℝ, 0 ≤ D → 4 * T ≤ sb → 2 * Real.pi / min ((2 ^ j / 2) / (2 ^ i / 2)) 1 ≤ sb →
    (∀ b : ℕ, b < Nat.clog 2 Mc + 1 → YoungBound allΘ (2 ^ b) (d * k * r₀) (2 * sb) N D) →
    ∀ K₃ : ℝ, ∑ S ∈ (primeBox (k * g) N).powerset, ‖∏ p ∈ S, sepF (ε + t * I) p‖ *
        ∑ u ∈ pairs N, (‖sepCoeff A (k * g) S (ε + t * I) u‖ ^ 2 +
          ‖sepCoeff' A (k * g) S (ε + t * I) u‖ ^ 2) ≤ K₃ * ∑ u ∈ pairs N, ‖A u‖ ^ 2 →
    ‖∑ S ∈ (primeBox (k * g) N).powerset, (∏ p ∈ S, sepF (ε + t * I) p) *
        ∑ x ∈ allPrim B₀, kappaInf Q ε k g r₀ j t x.1 * ∑ u ∈ pairs N, ∑ v ∈ pairs N,
          (if orthCond (d * k * r₀) u v then
            twist (sepCoeff A (k * g) S (ε + t * I)) x u *
              conj (twist (sepCoeff' A (k * g) S (ε + t * I)) x v) * wHat w T (logRatio u v) *
              fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) (ε + t * I)
                (ptSep (2 ^ i / 2) (2 ^ j / 2) (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ))
          else 0)‖ ≤
      (Nat.clog 2 Mc + 1 : ℕ) * (((d * k * r₀).totient : ℝ)⁻¹ * (Kκ * (C * (1 + ‖(ε : ℂ) + t * I‖) ^ 4 *
        Bw * (T * min ((2 ^ j / 2) / (2 ^ i / 2)) 1) * D))) * (K₃ * ∑ u ∈ pairs N, ‖A u‖ ^ 2) := by
  obtain ⟨C, hC, hfam⟩ := exists_family_kernel_bound
  refine ⟨C, hC, ?_⟩
  intro w T Bw hT hB Q ε hε hε2 k g d r₀ hk hd hg hsm hℓ A N B₀ i j Mc t hMc hMc' Kκ hκ sb D hD
    hs4 hsc hY K₃ hsep
  set s : ℂ := (ε : ℂ) + t * I with hsdef
  set ℓ := d * k * r₀ with hℓdef
  set L := min ((2 ^ j / 2 : ℝ) / (2 ^ i / 2)) 1 with hL
  have hKκ : 0 ≤ Kκ := (norm_nonneg _).trans (hκ 0)
  have hφ : (0 : ℝ) < ℓ.totient := Nat.cast_pos.2 (Nat.totient_pos.2 hℓ)
  have hL0 : 0 < L := lt_min (by positivity) one_pos
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  set Cst : ℝ := (ℓ.totient : ℝ)⁻¹ * (Kκ * (C * (1 + ‖s‖) ^ 4 * Bw * (T * L) * D)) with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  set nb : ℕ := Nat.clog 2 Mc + 1 with hnb
  -- each `S`
  have hS : ∀ S ∈ (primeBox (k * g) N).powerset,
      ‖(∏ p ∈ S, sepF s p) * ∑ x ∈ allPrim B₀, kappaInf Q ε k g r₀ j t x.1 *
        ∑ u ∈ pairs N, ∑ v ∈ pairs N,
          (if orthCond ℓ u v then
            twist (sepCoeff A (k * g) S s) x u * conj (twist (sepCoeff' A (k * g) S s) x v) *
              wHat w T (logRatio u v) * fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) s
                (ptSep (2 ^ i / 2) (2 ^ j / 2) (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ))
          else 0)‖ ≤
        (nb : ℝ) * Cst * (‖∏ p ∈ S, sepF s p‖ * ∑ u ∈ pairs N,
          (‖sepCoeff A (k * g) S s u‖ ^ 2 + ‖sepCoeff' A (k * g) S s u‖ ^ 2)) := by
    intro S _
    rw [norm_mul]
    rw [sum_allPrim_dyadic (ℓ := ℓ) hMc _ fun x hx ↦ by
      have h := kappaInf_ne_zero (left_ne_zero_of_mul hx)
      exact ⟨hMc' x.1 h.2, coprime_level_of h.1 hd hsm⟩]
    have hblock : ∀ b ∈ range nb, ‖∑ x ∈ primFam (2 ^ b) ℓ, kappaInf Q ε k g r₀ j t x.1 *
        ∑ u ∈ pairs N, ∑ v ∈ pairs N,
          (if orthCond ℓ u v then
            twist (sepCoeff A (k * g) S s) x u * conj (twist (sepCoeff' A (k * g) S s) x v) *
              wHat w T (logRatio u v) * fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) s
                (ptSep (2 ^ i / 2) (2 ^ j / 2) (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ))
          else 0)‖ ≤ Cst * ∑ u ∈ pairs N,
            (‖sepCoeff A (k * g) S s u‖ ^ 2 + ‖sepCoeff' A (k * g) S s u‖ ^ 2) := by
      intro b hb'
      have h := hfam w T Bw hT hB ℓ hℓ (2 ^ b) N (kappaInf Q ε k g r₀ j t) Kκ hκ
        (sepCoeff A (k * g) S s) (sepCoeff' A (k * g) S s) s (by simp [hsdef]; linarith)
        (by simp [hsdef]; linarith) (2 ^ i / 2) (2 ^ j / 2) (by positivity) (by positivity) sb D
        hs4 hsc (hY b (mem_range.1 hb'))
      rw [← sum_add_distrib] at h
      set Y := ‖∑ x ∈ primFam (2 ^ b) ℓ, kappaInf Q ε k g r₀ j t x.1 *
        ∑ u ∈ pairs N, ∑ v ∈ pairs N,
          (if orthCond ℓ u v then
            twist (sepCoeff A (k * g) S s) x u * conj (twist (sepCoeff' A (k * g) S s) x v) *
              wHat w T (logRatio u v) * fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) s
                (ptSep (2 ^ i / 2) (2 ^ j / 2) (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ))
          else 0)‖ with hY
      calc Y = (ℓ.totient : ℝ)⁻¹ * ((ℓ.totient : ℝ) * Y) := by field_simp
        _ ≤ (ℓ.totient : ℝ)⁻¹ * (Kκ * (C * (1 + ‖s‖) ^ 4 * Bw * (T * L) *
            (D * ∑ u ∈ pairs N, (‖sepCoeff A (k * g) S s u‖ ^ 2 +
              ‖sepCoeff' A (k * g) S s u‖ ^ 2)))) :=
            mul_le_mul_of_nonneg_left h (inv_nonneg.2 hφ.le)
        _ = _ := by rw [hCst]; ring
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (sum_le_sum hblock) (norm_nonneg _)).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    ring
  refine (norm_sum_le _ _).trans ((sum_le_sum hS).trans ?_)
  rw [← mul_sum]
  calc (nb : ℝ) * Cst * ∑ S ∈ (primeBox (k * g) N).powerset, ‖∏ p ∈ S, sepF s p‖ *
        ∑ u ∈ pairs N, (‖sepCoeff A (k * g) S s u‖ ^ 2 + ‖sepCoeff' A (k * g) S s u‖ ^ 2)
      ≤ (nb : ℝ) * Cst * (K₃ * ∑ u ∈ pairs N, ‖A u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsep (by positivity)
    _ = _ := by rw [hCst]

end Young.Hybrid
