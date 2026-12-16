import Mathlib
import Definitions.Def_E488_Counting

section
open Finset

open scoped Classical

namespace Erdos488

lemma Pr_pos : 0 < Pr := prod_pos fun _ hp => (Nat.mem_primesBelow.1 hp).2.pos

section window

variable (T : ℕ)

end window

end Erdos488
end

open Finset
open scoped Classical
open Erdos488
theorem solution : (Nat.totient Pr : ℝ) = Pr * W := by
  have hpf : Pr.primeFactors = Nat.primesBelow 62 :=
    Nat.primeFactors_prod fun p hp => (Nat.mem_primesBelow.1 hp).2
  have h := Nat.totient_mul_prod_primeFactors Pr
  rw [hpf] at h
  have h' : (Nat.totient Pr : ℝ) * Pr = Pr * ∏ p ∈ Nat.primesBelow 62, ((p : ℝ) - 1) := by
    have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at this
    have e1 : (∏ i ∈ Nat.primesBelow 62, (i : ℝ)) = Pr := by rw [Pr, Nat.cast_prod]
    have e2 : ∏ i ∈ Nat.primesBelow 62, ((i - 1 : ℕ) : ℝ) =
        ∏ p ∈ Nat.primesBelow 62, ((p : ℝ) - 1) := by
      refine prod_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (Nat.mem_primesBelow.1 hp).2.one_le, Nat.cast_one]
    rw [e1, e2] at this
    exact this
  have hW : W * Pr = ∏ p ∈ Nat.primesBelow 62, ((p : ℝ) - 1) := by
    rw [W, Pr, Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.mem_primesBelow.1 hp).2.ne_zero
    field_simp
  have hP : (Pr : ℝ) ≠ 0 := by exact_mod_cast Pr_pos.ne'
  apply mul_right_cancel₀ hP
  rw [h', ← hW]
  ring
