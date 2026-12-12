import Std

/-!
A checked obstruction to a naive nonexistence proof for Erdős problem 307.

The arithmetic derivative d satisfies d(1)=0, d(p)=1 on primes and the
Leibniz rule. A proposed proof by universal two-step contraction fails at
the squarefree product of the listed 68 primes.

We formalize its finite product arithmetic under the displayed assumptions
on d; we do not define the global arithmetic derivative here. The finite
trial-prime and distinctness checks are included separately. No global
nonexistence theorem is claimed.
-/

namespace Erdos307ProofAttempt

def product : List Nat → Nat
  | [] => 1
  | p :: rest => p * product rest

def numerator : List Nat → Nat
  | [] => 0
  | p :: rest => product rest + p * numerator rest

def factors : List Nat :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
   67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
   131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
   263, 269, 271, 277, 281, 283, 293, 311, 313, 331, 337, 347,
   349, 353, 367, 373]

/-- Trial division by every integer from 2 through n-1. -/
def trialPrime (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range (n - 2)).all (fun k => n % (k + 2) != 0)

def cofactor : Nat :=
  145149789215202632568628772183179030298053363086179309593520230718135764050751733218334107217141794080431472545402016746800476282767699074681

theorem factor_count : factors.length = 68 := by decide

set_option maxRecDepth 4096 in
theorem factor_trial_primes : factors.all trialPrime = true := by decide

theorem factor_distinct : factors.Pairwise (fun a b => a ≠ b) := by decide

theorem first_numerator : numerator factors = 30 * cofactor := by decide

theorem first_step_grows : product factors < numerator factors := by decide

theorem second_step_lower_bound : product factors < 31 * cofactor := by decide

theorem derivation_on_list
    (d : Nat → Nat)
    (h1 : d 1 = 0)
    (hmul : ∀ a b, d (a * b) = d a * b + a * d b) :
    ∀ xs : List Nat, (∀ p ∈ xs, d p = 1) → d (product xs) = numerator xs := by
  intro xs
  induction xs with
  | nil =>
      intro _
      simpa [product, numerator] using h1
  | cons p rest ih =>
      intro hall
      have hp : d p = 1 := hall p (by simp)
      have hrest : ∀ q ∈ rest, d q = 1 := by
        intro q hq
        exact hall q (by simp [hq])
      change d (p * product rest) = product rest + p * numerator rest
      rw [hmul, hp, ih hrest]
      simp

/-- For every derivation with these arithmetic-derivative values, both
    steps at this product increase. No factorization of cofactor is needed. -/
theorem two_steps_grow_at_witness
    (d : Nat → Nat)
    (h1 : d 1 = 0)
    (hmul : ∀ a b, d (a * b) = d a * b + a * d b)
    (hp : ∀ p ∈ factors, d p = 1)
    (h30 : d 30 = 31) :
    product factors < d (product factors) ∧
    product factors < d (d (product factors)) := by
  have hd := derivation_on_list d h1 hmul factors hp
  constructor
  · rw [hd]
    exact first_step_grows
  · have heq : d (d (product factors)) = 31 * cofactor + 30 * d cofactor := by
      rw [hd, first_numerator, hmul, h30]
    rw [heq]
    have h := second_step_lower_bound
    omega

/-- In contrast, the familiar squarefree value 30 shrinks after two steps. -/
theorem thirty_two_steps_decrease
    (d : Nat → Nat) (h30 : d 30 = 31) (h31 : d 31 = 1) :
    d (d 30) = 1 ∧ d (d 30) < 30 := by
  rw [h30, h31]
  decide

/-- Derive the required finite values from the prime axiom itself. This
    confirms that both signs occur under the usual derivative axioms. -/
theorem both_two_step_directions
    (d : Nat → Nat)
    (h1 : d 1 = 0)
    (hmul : ∀ a b, d (a * b) = d a * b + a * d b)
    (hprime : ∀ p, trialPrime p = true → d p = 1) :
    d (d 30) < 30 ∧ product factors < d (d (product factors)) := by
  have h2 : d 2 = 1 := hprime 2 (by decide)
  have h3 : d 3 = 1 := hprime 3 (by decide)
  have h5 : d 5 = 1 := hprime 5 (by decide)
  have h31 : d 31 = 1 := hprime 31 (by decide)
  have h30 : d 30 = 31 := by
    change d (2 * (3 * 5)) = 31
    rw [hmul, h2, hmul, h3, h5]
  have hp : ∀ p ∈ factors, d p = 1 := by
    intro p hp
    exact hprime p ((List.all_eq_true.mp factor_trial_primes) p hp)
  exact ⟨(thirty_two_steps_decrease d h30 h31).2,
    (two_steps_grow_at_witness d h1 hmul hp h30).2⟩

/-- The divisibility-only relaxation has a solution with the invalid tail 1.
    Thus a universal divisibility contradiction needs further hypotheses. -/
theorem divisibility_only_relaxation_has_solution :
    (2 * 5 - 1 * 1 : Nat) ∣ (2 * 1 + 5 * 5) ∧
    (2 * 5 - 1 * 1 : Nat) ∣ (2 * 2 + 5 * 1) ∧
    (1 * 3 + 2 = 5 * 1 : Prop) ∧
    (1 * 1 + 5 = 2 * 3 : Prop) := by
  decide

end Erdos307ProofAttempt

#print axioms Erdos307ProofAttempt.factor_trial_primes
#print axioms Erdos307ProofAttempt.factor_distinct
#print axioms Erdos307ProofAttempt.first_numerator
#print axioms Erdos307ProofAttempt.second_step_lower_bound
#print axioms Erdos307ProofAttempt.two_steps_grow_at_witness
#print axioms Erdos307ProofAttempt.thirty_two_steps_decrease
#print axioms Erdos307ProofAttempt.both_two_step_directions
#print axioms Erdos307ProofAttempt.divisibility_only_relaxation_has_solution
