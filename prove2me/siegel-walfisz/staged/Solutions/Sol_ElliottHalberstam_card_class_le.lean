import Mathlib
import Definitions.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution (n : ℕ) {q : ℕ} (a : ZMod q) :
    #{m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} ≤ n / q + 1 := by
  have hinj : Set.InjOn (fun m ↦ m / q) ({m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : Finset ℕ) := by
    intro m hm m' hm' h
    rw [mem_coe, mem_filter] at hm hm'
    have hmod : m % q = m' % q :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hm.2.trans hm'.2.symm)
    simp only at h
    rw [← Nat.div_add_mod m q, ← Nat.div_add_mod m' q, h, hmod]
  have hmaps : ∀ m ∈ ({m ∈ Ioc 0 n | ((m : ℕ) : ZMod q) = a} : Finset ℕ),
      m / q ∈ range (n / q + 1) := by
    intro m hm
    rw [mem_filter, mem_Ioc] at hm
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.2))
  simpa using card_le_card_of_injOn _ hmaps hinj
