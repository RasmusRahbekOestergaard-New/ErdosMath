import Mathlib
import Definitions.Def_E488_Counting
import Theorems.Thm_Erdos488_mem_window_of_dvd

open Finset
open scoped Classical
open Erdos488
variable (T : ℕ)
theorem solution (hT : 1 ≤ T) :
    #{k ∈ Icc 1 (67 * T - 1) | k ∈ Bset (Aset T)} = #(Aset T) := by
  congr 1
  ext k
  simp only [Bset, Aset, mem_filter, mem_Icc, mem_Ioc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hk1, hkn⟩, -, a, ha, hak⟩
    obtain ⟨hkS, hTk⟩ := mem_window_of_dvd ha.2 ha.1.1 hk1 hkn hak
    exact ⟨⟨hTk, hkn⟩, hkS⟩
  · rintro ⟨⟨hTk, hkn⟩, hkS⟩
    refine ⟨⟨by omega, hkn⟩, by omega, k, ?_, dvd_rfl⟩
    exact ⟨⟨hTk, hkn⟩, hkS⟩
