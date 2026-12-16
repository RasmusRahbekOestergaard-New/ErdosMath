/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.SInftyReduce
import Young.Hybrid.DyadicPartition

/-!
# Separation of the joint weight (blueprint, Lemma 5.2′ applied, Prop. 5.5 Step 8)

In the shifted part of `O₊`, the pair `(u, v)` is coupled, apart from characters and `ŵ`, only
through `ω₀(D/V) D^{s−1}`, `D = m₁ − m₂`. With a second dyadic weight `ω₀(m₂/M)` this is
`V^{s−1} f_s(z)` at the point `z = ptSep(M, V, m₁, m₂)`, where `f_s = fSep ω₀ ω₀ (V/M) s`
(`kernel_eq_fSep`). By Fourier inversion `f_s(z) = ∫ e(⟨w, z⟩) f̂_s(w) dw`, and the phase
`e(⟨w, z⟩)` splits as `c(w) · φ_w(u) · \bar{φ'_w(v)}` with unimodular `φ_w, φ'_w` when
`m₁ = u₁v₂`, `m₂ = v₁u₂` (`fourierChar_inner_ptSep`). So for each `w` the `(u, v)`-sum is a bilinear
form in the twisted coefficients `A_u φ_w(u)` and `A_v φ'_w(v)`, which have the same norms.
-/

open Finset Complex Real MeasureTheory
open scoped FourierTransform

namespace Young.Hybrid

/-- **The joint weight as a separated weight.** For `m₁, m₂ ≥ 1`, `M = 2^i/2`, `V = 2^j/2` and
`D = m₁ − m₂`: `ω₀(m₂/M) · 1[m₂ < m₁] ω₀(D/V) D^{s−1} = V^{s−1} fSep(ptSep(M, V, m₁, m₂))`. -/
theorem kernel_eq_fSep (s : ℂ) {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (i j : ℕ) :
    (omega0 (2 * m₂ / 2 ^ i) : ℂ) *
        (if m₂ < m₁ then (omega0 (2 * ((m₁ - m₂ : ℕ) : ℝ) / 2 ^ j) : ℂ) *
          (((m₁ - m₂ : ℕ) : ℝ) : ℂ) ^ (s - 1) else 0) =
      (((2 : ℝ) ^ j / 2 : ℝ) : ℂ) ^ (s - 1) *
        fSep omega0 omega0 ((2 ^ j / 2) / (2 ^ i / 2)) s
          (ptSep (2 ^ i / 2) (2 ^ j / 2) m₁ m₂) := by
  have hM : (0 : ℝ) < 2 ^ i / 2 := by positivity
  have hV : (0 : ℝ) < 2 ^ j / 2 := by positivity
  have h₁' : (0 : ℝ) < m₁ := by exact_mod_cast h₁
  have h₂' : (0 : ℝ) < m₂ := by exact_mod_cast h₂
  rw [fSep_ptSep omega0 omega0 s hM hV h₁' h₂']
  have e2 : (m₂ : ℝ) / (2 ^ i / 2) = 2 * m₂ / 2 ^ i := by field_simp
  rw [e2]
  split_ifs with hm
  · have hD : ((m₁ - m₂ : ℕ) : ℝ) = (m₁ : ℝ) - m₂ := by rw [Nat.cast_sub hm.le]
    have hD0 : (0 : ℝ) < (m₁ : ℝ) - m₂ := by
      have : (m₂ : ℝ) < m₁ := by exact_mod_cast hm
      linarith
    rw [psiSep_eq_cpow omega0 s (div_pos hD0 hV), hD]
    have e3 : ((m₁ : ℝ) - m₂) / (2 ^ j / 2) = 2 * ((m₁ : ℝ) - m₂) / 2 ^ j := by field_simp
    rw [e3]
    have hsplit : (((m₁ : ℝ) - m₂ : ℝ) : ℂ) ^ (s - 1) =
        (((2 : ℝ) ^ j / 2 : ℝ) : ℂ) ^ (s - 1) *
          (((2 * ((m₁ : ℝ) - m₂) / 2 ^ j) : ℝ) : ℂ) ^ (s - 1) := by
      rw [← Complex.mul_cpow_ofReal_nonneg hV.le (by positivity)]
      congr 1
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
    rw [hsplit]
    ring
  · have hle : (m₁ : ℝ) - m₂ ≤ 0 := by
      have : (m₁ : ℝ) ≤ m₂ := by exact_mod_cast (not_lt.1 hm)
      linarith
    rw [psiSep_eq_zero_of_lt tsupport_omega0 s (fun h ↦ by
      have := h.1
      rw [le_div_iff₀ hV] at this
      nlinarith)]
    ring

/-- The phase `e(θ) = exp(2πiθ)`. -/
noncomputable def phase (θ : ℝ) : ℂ := Complex.exp (2 * π * θ * I)

theorem fourierChar_eq_phase (θ : ℝ) : ((𝐞 θ : Circle) : ℂ) = phase θ := by
  rw [Real.fourierChar_apply, phase]
  push_cast
  ring_nf

theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem phase_neg (a : ℝ) : phase (-a) = (starRingEnd ℂ) (phase a) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

theorem norm_phase (a : ℝ) : ‖phase a‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp

/-- **The phase splits.** With `a = Re w`, `b = Im w / L`, `L = min(V/M, 1)`,
`c₀ = log(1 + V/(16M))`, and `m₁ = u₁v₂`, `m₂ = v₁u₂` (all `≥ 1`):
`e(⟨w, ptSep⟩) = e(−a log M − b c₀) · e(b log u₁ + (a−b) log u₂) · \bar{e(−(a−b) log v₁ − b log v₂)}`. -/
theorem fourierChar_inner_ptSep {M V : ℝ} (hM : 0 < M) (w : ℂ) {u v : ℕ × ℕ}
    (hu1 : 0 < u.1) (hu2 : 0 < u.2) (hv1 : 0 < v.1) (hv2 : 0 < v.2) :
    ((𝐞 (inner ℝ w (ptSep M V (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ))) : Circle) : ℂ) =
      phase (-(w.re * Real.log M) - w.im / min (V / M) 1 * Real.log (1 + V / M / 16)) *
        (phase (w.im / min (V / M) 1 * Real.log u.1 +
            (w.re - w.im / min (V / M) 1) * Real.log u.2) *
          (starRingEnd ℂ) (phase (-((w.re - w.im / min (V / M) 1) * Real.log v.1) -
            w.im / min (V / M) 1 * Real.log v.2))) := by
  rw [fourierChar_eq_phase, inner_complex_real, ← phase_neg, ← phase_add, ← phase_add]
  congr 1
  have a1 : (0 : ℝ) < u.1 := by exact_mod_cast hu1
  have a2 : (0 : ℝ) < u.2 := by exact_mod_cast hu2
  have b1 : (0 : ℝ) < v.1 := by exact_mod_cast hv1
  have b2 : (0 : ℝ) < v.2 := by exact_mod_cast hv2
  have hre : (ptSep M V (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ)).re =
      Real.log ((v.1 * u.2 : ℕ) / M) := rfl
  have him : (ptSep M V (u.1 * v.2 : ℕ) (v.1 * u.2 : ℕ)).im =
      (Real.log ((u.1 * v.2 : ℕ) / (v.1 * u.2 : ℕ)) - Real.log (1 + V / M / 16)) /
        min (V / M) 1 := rfl
  rw [hre, him]
  push_cast
  rw [Real.log_div (by positivity) hM.ne', Real.log_div (by positivity) (by positivity),
    Real.log_mul a1.ne' b2.ne', Real.log_mul b1.ne' a2.ne']
  ring

end Young.Hybrid
