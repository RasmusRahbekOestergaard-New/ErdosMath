import Mathlib
import Definitions.Def_E5_Covering
import Theorems.Thm_Erdos5_exists_residues_card_le
import Theorems.Thm_Erdos5_exists_assignment
import Theorems.Thm_Erdos5_card_unsifted_le

section
open Finset

namespace Erdos5

/-- Instance-free form of `exists_residues_card_le`: the uncovered elements form a subset `R'`
of `R` of size at most `|R| ∏_{p ∈ T} (1 - 1/p)`. -/
theorem exists_residues_subset (T : Finset ℕ) (hT : ∀ p ∈ T, 0 < p) (R : Finset ℕ) :
    ∃ (a : ℕ → ℕ) (R' : Finset ℕ), (∀ m ∈ R, m ∉ R' → ∃ p ∈ T, m ≡ a p [MOD p]) ∧
      (R'.card : ℝ) ≤ R.card * ∏ p ∈ T, (1 - 1 / (p : ℝ)) := by
  obtain ⟨a, ha⟩ := exists_residues_card_le T hT R
  refine ⟨a, _, fun m hm hm' => ?_, ha⟩
  by_contra hcon
  push Not at hcon
  exact hm' (mem_filter.2 ⟨hm, hcon⟩)

end Erdos5

namespace Erdos5

end Erdos5
end

open Finset
open Erdos5
theorem solution (C z y w : ℕ) (hzy : z ≤ y) (hyw : y ≤ w)
    (hcount : ((2 ^ (z + 1).primesBelow.card * (C * y).sqrt + C * Nat.primeCounting (C * y) : ℕ) : ℝ)
        * ∏ p ∈ (z + 1).primesBelow, (1 - 1 / (p : ℝ)) ≤ ((Ioc y w).filter Nat.Prime).card) :
    ∃ a : ℕ → ℕ, ∀ m ∈ Icc 1 (C * y), ∃ p, p.Prime ∧ p ≤ w ∧ m ≡ a p [MOD p] := by
  classical
  have hTpos : ∀ p ∈ (z + 1).primesBelow, 0 < p := fun p hp =>
    (Nat.prime_of_mem_primesBelow hp).pos
  obtain ⟨a₁, R₂, hR₂, ha₁⟩ :=
    exists_residues_subset (z + 1).primesBelow hTpos (unsifted (C * y) z y)
  have hδ : 0 ≤ ∏ p ∈ (z + 1).primesBelow, (1 - 1 / (p : ℝ)) :=
    prod_nonneg fun p hp => by
      have : (1 : ℝ) ≤ p := by exact_mod_cast hTpos p hp
      rw [sub_nonneg, div_le_one (by linarith)]; exact this
  have hcard : R₂.card ≤ ((Ioc y w).filter Nat.Prime).card := by
    have h1 : ((unsifted (C * y) z y).card : ℝ) ≤
        ((2 ^ (z + 1).primesBelow.card * (C * y).sqrt + C * Nat.primeCounting (C * y) : ℕ) : ℝ) := by
      exact_mod_cast card_unsifted_le C z y
    have : (R₂.card : ℝ) ≤ (((Ioc y w).filter Nat.Prime).card : ℝ) :=
      ha₁.trans ((mul_le_mul_of_nonneg_right h1 hδ).trans hcount)
    exact_mod_cast this
  obtain ⟨a₃, ha₃⟩ := exists_assignment R₂ _ hcard
  refine ⟨fun p => if p ≤ z then a₁ p else if p ≤ y then 0 else a₃ p, fun m hm => ?_⟩
  by_cases h1 : ∃ p, p.Prime ∧ z < p ∧ p ≤ y ∧ p ∣ m
  · obtain ⟨p, hp, hzp, hpy, hpm⟩ := h1
    refine ⟨p, hp, hpy.trans hyw, ?_⟩
    beta_reduce
    rw [if_neg (by omega), if_pos hpy]
    exact (Nat.modEq_zero_iff_dvd).2 hpm
  · have hmR₁ : m ∈ unsifted (C * y) z y := by
      rw [unsifted, mem_filter]
      exact ⟨hm, fun p hp hzp hpy hpm => h1 ⟨p, hp, hzp, hpy, hpm⟩⟩
    by_cases h2 : ∃ p ∈ (z + 1).primesBelow, m ≡ a₁ p [MOD p]
    · obtain ⟨p, hpT, hmp⟩ := h2
      have hpz : p ≤ z := Nat.lt_succ_iff.1 (Nat.lt_of_mem_primesBelow hpT)
      refine ⟨p, Nat.prime_of_mem_primesBelow hpT, by omega, ?_⟩
      beta_reduce
      rw [if_pos hpz]
      exact hmp
    · have hmR₂ : m ∈ R₂ := by
        by_contra hcon
        exact h2 (hR₂ m hmR₁ hcon)
      obtain ⟨p, hpL, hpm⟩ := ha₃ m hmR₂
      rw [mem_filter, mem_Ioc] at hpL
      refine ⟨p, hpL.2, hpL.1.2, ?_⟩
      beta_reduce
      rw [if_neg (by omega), if_neg (by omega), hpm]
