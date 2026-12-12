import Std

/-!
Parity obstruction for the case where both prime sets have odd size.

Every prime is 2 or odd. We prove a stronger statement for distinct lists
whose elements merely have that shape. The numerator/product equality is
the integer form of the reciprocal-product identity. Neither a global
prime predicate nor the full 125-per-side theorem is defined in this file.
-/

namespace Erdos307Parity

def product : List Nat → Nat
  | [] => 1
  | p :: rest => p * product rest

def numerator : List Nat → Nat
  | [] => 0
  | p :: rest => product rest + p * numerator rest

def PrimeShaped (xs : List Nat) : Prop :=
  ∀ p ∈ xs, p = 2 ∨ p % 2 = 1

theorem product_odd : ∀ xs : List Nat,
    (∀ p ∈ xs, p % 2 = 1) → product xs % 2 = 1 := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons p rest ih =>
      intro hall
      have hp := hall p (by simp)
      have hr : ∀ q ∈ rest, q % 2 = 1 := by
        intro q hq
        exact hall q (by simp [hq])
      simp [product, Nat.mul_mod, hp, ih hr]

theorem numerator_parity_all_odd : ∀ xs : List Nat,
    (∀ p ∈ xs, p % 2 = 1) → numerator xs % 2 = xs.length % 2 := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons p rest ih =>
      intro hall
      have hp := hall p (by simp)
      have hr : ∀ q ∈ rest, q % 2 = 1 := by
        intro q hq
        exact hall q (by simp [hq])
      have hprod := product_odd rest hr
      have hnum := ih hr
      simp [numerator, Nat.add_mod, Nat.mul_mod, hp, hprod, hnum, Nat.add_comm]

theorem all_odd_of_no_two (xs : List Nat)
    (hshape : PrimeShaped xs) (hno : 2 ∉ xs) :
    ∀ p ∈ xs, p % 2 = 1 := by
  intro p hp
  rcases hshape p hp with htwo | hodd
  · subst p
    exact False.elim (hno hp)
  · exact hodd

theorem product_even_of_two : ∀ xs : List Nat,
    2 ∈ xs → product xs % 2 = 0 := by
  intro xs
  induction xs with
  | nil => simp
  | cons p rest ih =>
      intro htwo
      rcases List.mem_cons.mp htwo with hp | hr
      · have hp' : p = 2 := hp.symm
        simp [product, hp']
      · simp [product, Nat.mul_mod, ih hr]

theorem numerator_odd_of_two : ∀ xs : List Nat,
    xs.Pairwise (· ≠ ·) → PrimeShaped xs →
    2 ∈ xs → numerator xs % 2 = 1 := by
  intro xs
  induction xs with
  | nil => simp
  | cons p rest ih =>
      intro hdist hshape htwo
      have hrest_dist := (List.pairwise_cons.mp hdist).2
      have hrest_shape : PrimeShaped rest := by
        intro q hq
        exact hshape q (by simp [hq])
      by_cases hp : p = 2
      · subst p
        have hno : 2 ∉ rest := by
          intro hr
          exact (List.pairwise_cons.mp hdist).1 2 hr rfl
        have hprod := product_odd rest (all_odd_of_no_two rest hrest_shape hno)
        simp [numerator, Nat.add_mod, hprod]
      · have hr : 2 ∈ rest := by
          rcases List.mem_cons.mp htwo with heq | hr
          · exact False.elim (hp heq.symm)
          · exact hr
        have hpodd : p % 2 = 1 := by
          rcases hshape p (by simp) with heq | ho
          · exact False.elim (hp heq)
          · exact ho
        have hprod := product_even_of_two rest hr
        have hnum := ih hrest_dist hrest_shape hr
        simp [numerator, Nat.add_mod, Nat.mul_mod, hprod, hnum, hpodd]

theorem numerator_odd_for_odd_size
    (xs : List Nat) (hdist : xs.Pairwise (· ≠ ·))
    (hshape : PrimeShaped xs) (hlen : xs.length % 2 = 1) :
    numerator xs % 2 = 1 := by
  by_cases htwo : 2 ∈ xs
  · exact numerator_odd_of_two xs hdist hshape htwo
  · rw [numerator_parity_all_odd xs (all_odd_of_no_two xs hshape htwo)]
    exact hlen

/-- In particular, odd sizes 125 and 125 force the exclusion of 2. -/
theorem no_two_when_both_sizes_odd
    (P Q : List Nat)
    (hdP : P.Pairwise (· ≠ ·)) (hdQ : Q.Pairwise (· ≠ ·))
    (hsP : PrimeShaped P) (hsQ : PrimeShaped Q)
    (hlP : P.length % 2 = 1) (hlQ : Q.length % 2 = 1)
    (heq : numerator P * numerator Q = product P * product Q) :
    2 ∉ P ∧ 2 ∉ Q := by
  have hnP := numerator_odd_for_odd_size P hdP hsP hlP
  have hnQ := numerator_odd_for_odd_size Q hdQ hsQ hlQ
  have hprod : (product P * product Q) % 2 = 1 := by
    rw [← heq, Nat.mul_mod, hnP, hnQ]
  constructor
  · intro htwo
    have hzero := product_even_of_two P htwo
    have h : (product P * product Q) % 2 = 0 := by simp [Nat.mul_mod, hzero]
    omega
  · intro htwo
    have hzero := product_even_of_two Q htwo
    have h : (product P * product Q) % 2 = 0 := by simp [Nat.mul_mod, hzero]
    omega

end Erdos307Parity

#print axioms Erdos307Parity.numerator_odd_for_odd_size
#print axioms Erdos307Parity.no_two_when_both_sizes_odd
