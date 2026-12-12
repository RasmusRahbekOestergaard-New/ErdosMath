import Std

/-!
Algebra for opposite-side two-prime completions in Erdős problem 307.

For fixed disjoint prime cores P0,Q0, interpret:
 a = product P0, b = product Q0,
 u = sum_{s in P0} a/s, v = sum_{t in Q0} b/t.
Adding a fresh prime p to P0 and q to Q0 forces the two equations below.

Only their natural-number algebra is formalized here. This file does not
formalize the prime-set reduction, prove nonexistence of all completions,
handle two added primes on the same side, or solve Erdős problem 307.
-/

namespace Erdos307TailCompletion

theorem first_elimination
    (a b u v p q : Nat)
    (hP : u * p + a = b * q)
    (hQ : v * q + b = a * p) :
    (a * b) * p = (u * v) * p + a * v + b * b := by
  calc
    (a * b) * p = b * (a * p) := by ac_rfl
    _ = b * (v * q + b) := by rw [← hQ]
    _ = v * (b * q) + b * b := by
      simp only [Nat.mul_add]
      ac_rfl
    _ = v * (u * p + a) + b * b := by rw [← hP]
    _ = (u * v) * p + a * v + b * b := by
      simp only [Nat.mul_add]
      ac_rfl

theorem second_elimination
    (a b u v p q : Nat)
    (hP : u * p + a = b * q)
    (hQ : v * q + b = a * p) :
    (a * b) * q = (u * v) * q + a * a + b * u := by
  have h := first_elimination b a v u q p hQ hP
  simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

theorem determinant_positive
    (a b u v p q : Nat)
    (hb : 0 < b)
    (hP : u * p + a = b * q)
    (hQ : v * q + b = a * p) :
    u * v < a * b := by
  have h := first_elimination a b u v p q hP hQ
  have hbb : 0 < b * b := Nat.mul_pos hb hb
  by_cases hlt : u * v < a * b
  · exact hlt
  · have hle : a * b ≤ u * v := by omega
    have hmul := Nat.mul_le_mul_right p hle
    omega

theorem completion_products
    (a b u v p q : Nat)
    (hP : u * p + a = b * q)
    (hQ : v * q + b = a * p) :
    (a * b - u * v) * p = a * v + b * b ∧
    (a * b - u * v) * q = a * a + b * u := by
  have hp := first_elimination a b u v p q hP hQ
  have hq := second_elimination a b u v p q hP hQ
  constructor
  · rw [Nat.sub_mul]
    omega
  · rw [Nat.sub_mul]
    omega

/-- Failed divisibility excludes every natural p,q, with no size bound. -/
theorem no_completion_of_nondivisibility
    (a b u v : Nat)
    (hn : ¬ (a * b - u * v) ∣ (a * v + b * b)) :
    ¬ ∃ p q : Nat, u * p + a = b * q ∧ v * q + b = a * p := by
  rintro ⟨p, q, hP, hQ⟩
  have hp := (completion_products a b u v p q hP hQ).1
  exact hn ⟨p, hp.symm⟩

/-- Positive core products make the opposite-side completion unique. -/
theorem completion_unique
    (a b u v p q s t : Nat)
    (hb : 0 < b)
    (hP : u * p + a = b * q)
    (hQ : v * q + b = a * p)
    (hS : u * s + a = b * t)
    (hT : v * t + b = a * s) :
    p = s ∧ q = t := by
  have hpos := determinant_positive a b u v p q hb hP hQ
  have hD : 0 < a * b - u * v := by omega
  have h1 := completion_products a b u v p q hP hQ
  have h2 := completion_products a b u v s t hS hT
  constructor
  · exact Nat.eq_of_mul_eq_mul_left hD (h1.1.trans h2.1.symm)
  · exact Nat.eq_of_mul_eq_mul_left hD (h1.2.trans h2.2.symm)

end Erdos307TailCompletion

#print axioms Erdos307TailCompletion.first_elimination
#print axioms Erdos307TailCompletion.second_elimination
#print axioms Erdos307TailCompletion.determinant_positive
#print axioms Erdos307TailCompletion.completion_products
#print axioms Erdos307TailCompletion.no_completion_of_nondivisibility
#print axioms Erdos307TailCompletion.completion_unique


namespace Erdos307TailCompletion

/-- Fixed cores cannot produce a smaller replacement first tail. Any valid
    descent for the prime-set problem must change the cores themselves. -/
theorem no_smaller_first_tail
    (a b u v p q : Nat)
    (hb : 0 < b)
    (hP : u * p + a = b * q)
    (hQ : v * q + b = a * p) :
    ¬ ∃ s t : Nat, s < p ∧ u * s + a = b * t ∧ v * t + b = a * s := by
  rintro ⟨s, t, hs, hS, hT⟩
  have heq := completion_unique a b u v p q s t hb hP hQ hS hT
  omega

end Erdos307TailCompletion

#print axioms Erdos307TailCompletion.no_smaller_first_tail
