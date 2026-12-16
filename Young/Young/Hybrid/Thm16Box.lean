/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.Thm16Shift

/-!
# Theorem 1.6: the bound for one box

`S ≤ S_∞ − S_{≤Y}`, and `S_∞ − S_{≤Y}` is the diagonal of `S_∞`, minus the prefactor times the
main-term difference, plus `2 Re O₊′`, minus the shifted part of `S_{≤Y}`.
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid

/-- `S_∞ = diag + O + conj O` with `O = Σ_q w(q/Q) qk O₊(q)`. -/
theorem smoothSumInf_eq_diag_add (w : YWeight) {Q T N : ℝ} {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T)
    (α : ℕ × ℕ → ℂ) :
    ((smoothSumP w (k := k) (fun _ _ ↦ True) Q T N α : ℝ) : ℂ) =
      (∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) *
        ∑ x ∈ pairs N, sInfTerm w T (q * k) α x x) +
      ((∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) * offPlus w T N (q * k) α) +
        conj (∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) * offPlus w T N (q * k) α)) := by
  rw [smoothSumInf_eq w hk hT α, map_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [sum_sInfTerm_eq, ← Complex.add_conj]
  simp only [map_mul, Complex.conj_ofReal, map_natCast]
  ring

/-- The bound `S ≤ ‖diag‖ + ‖c‖ ‖main difference‖ + 2 ‖O₊′‖ + ‖S′_{≤Y}‖`. -/
theorem smoothSum_le_pieces (w : YWeight) {Q T N Y ε : ℝ} {k B J : ℕ} (hQ : 0 < Q) (hT : 0 < T)
    (hε : 0 < ε) (hε1 : ε < 1) (hk : 1 ≤ k) (hYQ : Y ≤ Q / 4) (α : ℕ × ℕ → ℂ)
    (hα : ∀ x, ¬ Nat.Coprime (x.1 * x.2) k → α x = 0) (hNB : ⌊N⌋₊ * ⌊N⌋₊ ≤ B)
    (hB : 4 * ((⌊N⌋₊ * ⌊N⌋₊ : ℕ) : ℝ) / (k * Q) ≤ B) (hJ : ⌊N⌋₊ * ⌊N⌋₊ ≤ 2 ^ J) :
    let Minf := ∑ x ∈ pairs N, ∑ y ∈ pairs N,
          if mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y <
              mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y then
            α x * conj (α y) * wHat w T (logRatio x y) * aInf Q k B J x y
          else 0
    smoothSum w Q k T N α ≤
      ‖∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) *
        ∑ x ∈ pairs N, sInfTerm w T (q * k) α x x‖ +
      ‖((Q * k : ℝ) : ℂ) * mellinW w 1 * eProd 1‖ *
        ‖(∑ u ∈ pairs N, ∑ v ∈ pairs N, α u * conj (α v) * wHat w T (logRatio u v) *
          aSmall Q Y k u v) - (Minf + conj Minf)‖ +
      2 * ‖1 / (2 * Real.pi) * ∫ t, phiLine (wDual w) ε t * hTot w Q T N ε k B J α t‖ +
      ‖smallPart w Q T N Y k α (shiftF w Q ε k)‖ := by
  intro Minf
  have hk0 : k ≠ 0 := by omega
  have h1 := smoothSum_le_sub w hQ hT hYQ α (k := k) (N := N)
  set Sinf := smoothSumP w (k := k) (fun _ _ ↦ True) Q T N α
  set Ssm := smoothSumP w (k := k) (fun _ ψ ↦ (charSize ψ : ℝ) ≤ Y) Q T N α
  have hinf := smoothSumInf_eq_diag_add w hk hT α (Q := Q) (N := N)
  rw [sum_offPlus_main_shift w hQ hε hε1 hk0 α hα hNB hB hJ, mainInf_eq, shiftTotal_eq w hQ hε hε1
    hk0 α] at hinf
  have hsm := smoothSumSmall_split w hk hQ hT hε hε1 α (Y := Y) (N := N)
  rw [smallPart_main_eq] at hsm
  set c := ((Q * k : ℝ) : ℂ) * mellinW w 1 * eProd 1 with hc
  have hcc : conj c = c := conj_mainConst w Q k
  set dg := ∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) *
    ∑ x ∈ pairs N, sInfTerm w T (q * k) α x x
  set sh := 1 / (2 * Real.pi) * ∫ t, phiLine (wDual w) ε t * hTot w Q T N ε k B J α t
  set As := ∑ u ∈ pairs N, ∑ v ∈ pairs N, α u * conj (α v) * wHat w T (logRatio u v) *
    aSmall Q Y k u v
  set sp := smallPart w Q T N Y k α (shiftF w Q ε k)
  have key : ((Sinf - Ssm : ℝ) : ℂ) = dg - c * (As - (Minf + conj Minf)) + (sh + conj sh) - sp := by
    push_cast
    rw [hinf, hsm, map_add, map_mul, hcc]
    ring
  have h2 : Sinf - Ssm ≤ ‖((Sinf - Ssm : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
  rw [key] at h2
  refine h1.trans (h2.trans ?_)
  have e1 := norm_sub_le (dg - c * (As - (Minf + conj Minf)) + (sh + conj sh)) sp
  have e2 := norm_add_le (dg - c * (As - (Minf + conj Minf))) (sh + conj sh)
  have e3 := norm_sub_le dg (c * (As - (Minf + conj Minf)))
  have e4 := norm_add_le sh (conj sh)
  rw [RCLike.norm_conj] at e4
  rw [norm_mul] at e3
  linarith

end Young.Hybrid
