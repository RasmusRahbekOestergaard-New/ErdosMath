import Mathlib
import Definitions.Def_EH_LargeSieve
import Theorems.Thm_ElliottHalberstam_norm_gaussSum_sq
import Theorems.Thm_ElliottHalberstam_gaussSum_mul_sum
import Theorems.Thm_ElliottHalberstam_sum_characters_normSq

section
open Finset

namespace ElliottHalberstam

section zmod

variable {q : ℕ} [NeZero q]

theorem sum_isUnit_eq (g : ZMod q → ℝ) :
    ∑ j : ZMod q with IsUnit j, g j = ∑ b ∈ range q with Nat.Coprime b q, g (b : ZMod q) := by
  symm
  refine sum_bij (fun b _ ↦ (b : ZMod q)) (fun b hb ↦ ?_) (fun b hb b' hb' h ↦ ?_)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · rw [mem_filter] at hb
    exact mem_filter.2 ⟨mem_univ _, (ZMod.isUnit_iff_coprime b q).2 hb.2⟩
  · rw [mem_filter, mem_range] at hb hb'
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hb.1, ZMod.val_natCast_of_lt hb'.1] at this
  · rw [mem_filter] at hj
    refine ⟨j.val, mem_filter.2 ⟨mem_range.2 (ZMod.val_lt j), ?_⟩, ZMod.natCast_zmod_val j⟩
    exact (ZMod.isUnit_iff_coprime j.val q).1 (by rw [ZMod.natCast_zmod_val]; exact hj.2)

theorem stdAddChar_eq_eC (b : ℕ) (m : ℤ) :
    ZMod.stdAddChar (-((b : ZMod q) * (m : ZMod q))) = eC ((m : ℝ) * (-(b : ℝ) / q)) := by
  have h : (-((b : ZMod q) * (m : ZMod q))) = ((-(b * m) : ℤ) : ZMod q) := by push_cast; ring
  rw [h, ZMod.stdAddChar_coe, eC]
  congr 1
  push_cast
  ring

end zmod

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
open scoped Classical
open ElliottHalberstam in
theorem solution (M : ℤ) (N : ℕ) (a : ℕ → ℂ) :
    (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ n ∈ range N, a n * χ⁻¹ (-((M + n : ℤ) : ZMod q))‖ ^ 2 ≤
      q.totient * ∑ b ∈ range q with Nat.Coprime b q,
        ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * (-(b : ℝ) / q))‖ ^ 2 := by
  set U : ZMod q → ℂ := fun j ↦
    ∑ n ∈ range N, a n * ZMod.stdAddChar (-(j * ((M + n : ℤ) : ZMod q))) with hU
  have h1 : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      (q : ℝ) * ‖∑ n ∈ range N, a n * χ⁻¹ (-((M + n : ℤ) : ZMod q))‖ ^ 2 =
        ‖∑ j : ZMod q, χ j * U j‖ ^ 2 := by
    intro χ hχ
    have h := gaussSum_mul_sum hχ (range N) a (fun n ↦ ((M + n : ℤ) : ZMod q))
    rw [← norm_gaussSum_sq hχ, ← mul_pow, ← norm_mul, h]
  have hUb : ∀ b : ℕ, U (b : ZMod q) =
      ∑ n ∈ range N, a n * eC (((M : ℝ) + n) * (-(b : ℝ) / q)) := by
    intro b
    simp only [hU]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [stdAddChar_eq_eC]; push_cast; rfl
  calc (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ n ∈ range N, a n * χ⁻¹ (-((M + n : ℤ) : ZMod q))‖ ^ 2
      = ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ‖∑ j : ZMod q, χ j * U j‖ ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun χ hχ ↦ h1 χ (mem_filter.1 hχ).2
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖∑ j : ZMod q, χ j * U j‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = q.totient * ∑ j : ZMod q with IsUnit j, ‖U j‖ ^ 2 := sum_characters_normSq U
    _ = q.totient * ∑ b ∈ range q with Nat.Coprime b q, ‖U (b : ZMod q)‖ ^ 2 := by
        rw [sum_isUnit_eq fun j ↦ ‖U j‖ ^ 2]
    _ = _ := by simp_rw [hUb]
