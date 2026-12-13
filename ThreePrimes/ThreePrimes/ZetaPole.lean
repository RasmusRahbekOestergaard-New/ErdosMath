/-
The Dirichlet series of `Λ − 1` near `s = 1`.
-/
import ElliottHalberstam.LogDerivBounds

/-!
# `−ζ'/ζ − ζ` is holomorphic on `Re s ≥ 1`

Both `−ζ'/ζ` and `ζ` have a simple pole with residue `1` at `s = 1`, so their difference

`B(s) = −ζ'(s)/ζ(s) − ζ(s) = ∑ (Λ(n) − 1) n^{-s}`  (`Re s > 1`)

extends holomorphically to a neighbourhood of `Re s ≥ 1`.  Concretely, with the entire function
`G(s) = (s − 1) ζ(s)` (`zetaG`, `G(1) = 1`), `B = −G'/G − (G(s) − 1)/(s − 1)` (`poleB`), and
`G` has no zeros on `Re s ≥ 1`.

By compactness all derivatives of `B` are bounded on `1 ≤ Re s ≤ 2`, `|Im s| ≤ T`, so
(`exists_norm_LSeries_vmSub_le_of_im_le`)

`|∑ (Λ(n) − 1) (log n)^k n^{-s}| ≤ C(k, T)`  for `1 < Re s ≤ 2`, `|Im s| ≤ T`.

This is the only place where the pole of `ζ` is handled; away from the real axis the bounds of
the Elliott–Halberstam folder apply.
-/

open Complex Filter Topology LSeries

open scoped ArithmeticFunction.vonMangoldt

namespace ThreePrimes

/-- `G(s) = (s − 1) ζ(s)`, with `G(1) = 1`. -/
noncomputable def zetaG : ℂ → ℂ := Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1

theorem zetaG_of_ne {s : ℂ} (hs : s ≠ 1) : zetaG s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs _ _

theorem zetaG_one : zetaG 1 = 1 := Function.update_self _ _ _

theorem differentiable_zetaG : Differentiable ℂ zetaG := by
  have h := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (f := zetaG)
    (s := Set.univ) (c := 1) Filter.univ_mem).1 ⟨?_, ?_⟩
  · exact differentiableOn_univ.1 h
  · intro z hz
    have hz1 : z ≠ 1 := hz.2
    apply DifferentiableAt.differentiableWithinAt
    have : zetaG =ᶠ[𝓝 z] fun s ↦ (s - 1) * riemannZeta s := by
      filter_upwards [isOpen_ne.mem_nhds hz1] with w hw using zetaG_of_ne hw
    exact ((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta hz1)).congr_of_eventuallyEq this
  · simpa [zetaG, continuousAt_update_same] using riemannZeta_residue_one

theorem zetaG_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : zetaG s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [zetaG_one]; exact one_ne_zero
  · rw [zetaG_of_ne hs1]
    exact mul_ne_zero (sub_ne_zero.2 hs1) (riemannZeta_ne_zero_of_one_le_re hs)

/-- `B(s) = −G'(s)/G(s) − (G(s) − 1)/(s − 1)`. -/
noncomputable def poleB (s : ℂ) : ℂ := -deriv zetaG s / zetaG s - dslope zetaG 1 s

/-- The zero-free set of `G`. -/
def zetaGU : Set ℂ := {s | zetaG s ≠ 0}

theorem isOpen_zetaGU : IsOpen zetaGU :=
  isOpen_compl_singleton.preimage differentiable_zetaG.continuous

theorem differentiableOn_poleB : DifferentiableOn ℂ poleB zetaGU := by
  have hG := differentiable_zetaG.differentiableOn (s := zetaGU)
  have hdG : DifferentiableOn ℂ (deriv zetaG) zetaGU :=
    (differentiable_zetaG.differentiableOn (s := Set.univ)).deriv isOpen_univ
      |>.mono (Set.subset_univ _)
  have hdsl : DifferentiableOn ℂ (dslope zetaG 1) zetaGU :=
    ((Complex.differentiableOn_dslope Filter.univ_mem).2
      (differentiable_zetaG.differentiableOn)).mono (Set.subset_univ _)
  exact (hdG.neg.div hG fun s hs ↦ hs).sub hdsl

/-- The coefficients `Λ(n) − 1`. -/
noncomputable def vmSub : ℕ → ℂ := fun n ↦ (Λ n : ℂ) - 1

theorem LSeriesSummable_vmSub {s : ℂ} (hs : 1 < s.re) : LSeriesSummable vmSub s := by
  have h1 : LSeriesSummable (fun n ↦ (Λ n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have h2 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.2 hs
  exact h1.sub h2

theorem abscissaOfAbsConv_vmSub_le : abscissaOfAbsConv vmSub ≤ 1 :=
  abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
    LSeriesSummable_vmSub (by simpa using hy)

/-- `B(s) = ∑ (Λ(n) − 1) n^{-s}` for `Re s > 1`. -/
theorem poleB_eq_LSeries {s : ℂ} (hs : 1 < s.re) : poleB s = LSeries vmSub s := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  -- the derivative of `G` at `s`
  have hev : zetaG =ᶠ[𝓝 s] fun w ↦ (w - 1) * riemannZeta w := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with w hw using zetaG_of_ne hw
  have hderiv : deriv zetaG s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [hev.deriv_eq]
    have h : HasDerivAt (fun w ↦ (w - 1) * riemannZeta w)
        (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
      ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs1).hasDerivAt
    rw [h.deriv, one_mul]
  have hdslope : dslope zetaG 1 s = ((s - 1) * riemannZeta s - 1) / (s - 1) := by
    rw [dslope_of_ne _ hs1, slope_def_field, zetaG_of_ne hs1, zetaG_one]
  -- the L-series side
  have hsum1 : LSeriesSummable (fun n ↦ (Λ n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hsum2 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.2 hs
  have hL : LSeries vmSub s = -deriv riemannZeta s / riemannZeta s - riemannZeta s := by
    have : vmSub = (fun n ↦ (Λ n : ℂ)) - 1 := rfl
    rw [this, LSeries_sub hsum1 hsum2, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
      LSeries_one_eq_riemannZeta hs]
  rw [hL, poleB, hderiv, hdslope, zetaG_of_ne hs1]
  field_simp
  ring

theorem logMul_iterate_vmSub (k n : ℕ) :
    logMul^[k] vmSub n = ((Λ n : ℂ) - 1) * ((Real.log n : ℝ) : ℂ) ^ k := by
  rw [ElliottHalberstam.logMul_iterate_apply, vmSub, mul_comm]

/-- `B^{(k)}(s) = (−1)^k ∑ (Λ(n) − 1) (log n)^k n^{-s}` for `Re s > 1`. -/
theorem iteratedDeriv_poleB {s : ℂ} (hs : 1 < s.re) (k : ℕ) :
    iteratedDeriv k poleB s = (-1) ^ k * LSeries (logMul^[k] vmSub) s := by
  have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const continuous_re
  have hev : poleB =ᶠ[𝓝 s] LSeries vmSub := by
    filter_upwards [hopen.mem_nhds hs] with w hw using poleB_eq_LSeries hw
  rw [hev.iteratedDeriv_eq]
  exact LSeries_iteratedDeriv k (lt_of_le_of_lt abscissaOfAbsConv_vmSub_le (by exact_mod_cast hs))

/-- **Near the pole**: for every `k` and `T` there is `C` with
`|∑ (Λ(n) − 1) (log n)^k n^{-s}| ≤ C` for `1 < Re s ≤ 2`, `|Im s| ≤ T`. -/
theorem exists_norm_LSeries_vmSub_le_of_im_le (k : ℕ) (T : ℝ) :
    ∃ C : ℝ, ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → |s.im| ≤ T →
      ‖LSeries (fun n ↦ ((Λ n : ℂ) - 1) * ((Real.log n : ℝ) : ℂ) ^ k) s‖ ≤ C := by
  set K : Set ℂ := Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (-T) T with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKU : K ⊆ zetaGU := fun s hs ↦ zetaG_ne_zero (Complex.mem_reProdIm.1 hs).1.1
  have han : AnalyticOnNhd ℂ poleB zetaGU := differentiableOn_poleB.analyticOnNhd isOpen_zetaGU
  have hcont : ContinuousOn (iteratedDeriv k poleB) K := by
    rw [iteratedDeriv_eq_iterate]
    exact ((han.iterated_deriv k).continuousOn).mono hKU
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hcont
  refine ⟨C, fun s hs1 hs2 hsT ↦ ?_⟩
  have hsK : s ∈ K := Complex.mem_reProdIm.2 ⟨⟨hs1.le, hs2⟩, abs_le.1 hsT⟩
  have h := hC s hsK
  rw [iteratedDeriv_poleB hs1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h
  have hcongr : LSeries (logMul^[k] vmSub) s =
      LSeries (fun n ↦ ((Λ n : ℂ) - 1) * ((Real.log n : ℝ) : ℂ) ^ k) s :=
    LSeries_congr (fun {n} _ ↦ logMul_iterate_vmSub k n) s
  rwa [hcongr] at h

end ThreePrimes
