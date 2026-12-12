import Erdos307.Basic

/-!
# Erdős Problem 307: lemmas for the case `|P ∪ Q| = 60`

Write `S = insert r R` (`r ∉ R`), `M' = ∏ R`, `N' = num R`, `α = N' + 2M'`, `β = N' - 2M'`.

* `num_insert_two`: `num S ± 2 ∏ S = r (N' ± 2M') + M'`, so the square test for `S` becomes
  "`r α + M'` and `r β + M'` are squares".
* `kill_prime`, `kill_jacobi`: if a prime `ℓ ∣ α` has `M'` a non-residue mod `ℓ` (or some `d ∣ α`
  has Jacobi symbol `(M' | d) = -1`), then `r α + M'` is never a square, for any `r`.
  One such certificate excludes a 59-element base `R` for every possible largest prime `r`.
* `tail_bound`: if `r ∈ Q` in a solution, then `r · ∏ (Q \ {r}) = num P`, so `r ≤ num P`.
  (Since `num R = num P · ∏ Q' + ∏ P · num Q' ≥ num P` for `R = P ∪ Q'`, this bounds the largest
  prime by `num R = Σ' · M'`; that last step is not formalised here.)
-/

namespace Erdos307

open Finset

/-- Adding one element `r` to `R`: the two quantities of the square test. -/
theorem num_insert_two {r : ℕ} {R : Finset ℕ} (hr : r ∉ R) :
    ((num (insert r R) : ℤ) + 2 * ∏ t ∈ insert r R, (t : ℤ) =
        r * ((num R : ℤ) + 2 * ∏ t ∈ R, (t : ℤ)) + ∏ t ∈ R, (t : ℤ)) ∧
    ((num (insert r R) : ℤ) - 2 * ∏ t ∈ insert r R, (t : ℤ) =
        r * ((num R : ℤ) - 2 * ∏ t ∈ R, (t : ℤ)) + ∏ t ∈ R, (t : ℤ)) := by
  rw [num_insert hr, prod_insert hr]
  push_cast
  constructor <;> ring

/-- If a prime `ℓ` divides `α` and `M'` is not a square mod `ℓ`, then `r α + M'` is never a
square. -/
theorem kill_prime {ℓ : ℕ} [Fact ℓ.Prime] {α M' : ℤ} (hdvd : (ℓ : ℤ) ∣ α)
    (hM : ¬ IsSquare (M' : ZMod ℓ)) (r : ℤ) : ¬ IsSquare (r * α + M') := by
  rintro ⟨x, hx⟩
  apply hM
  refine ⟨(x : ZMod ℓ), ?_⟩
  have hα : (α : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd α ℓ).2 hdvd
  have := congrArg (fun z : ℤ => (z : ZMod ℓ)) hx
  push_cast at this
  rw [hα, mul_zero, zero_add] at this
  exact this

/-- Jacobi-symbol version: no factorisation of `d` is needed. -/
theorem kill_jacobi {d : ℕ} {α M' : ℤ} (hdvd : (d : ℤ) ∣ α) (hJ : jacobiSym M' d = -1)
    (r : ℤ) : ¬ IsSquare (r * α + M') := by
  obtain ⟨ℓ, hℓ, hℓd, hℓJ⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
  have : Fact ℓ.Prime := ⟨hℓ⟩
  refine kill_prime (ℓ := ℓ) ((Int.natCast_dvd_natCast.2 hℓd).trans hdvd) ?_ r
  rw [← legendreSym.eq_neg_one_iff, jacobiSym.legendreSym.to_jacobiSym]
  exact hℓJ

/-- **Tail bound.** In a solution with `r ∈ Q` (primes, or pairwise coprime positive integers),
`r * ∏ Q' = num P` where `Q' = Q.erase r`; in particular `r ≤ num P`. -/
theorem tail_bound {P Q : Finset ℕ}
    (hP : (P : Set ℕ).Pairwise Nat.Coprime) (hQ : (Q : Set ℕ).Pairwise Nat.Coprime)
    (hP0 : ∀ p ∈ P, 0 < p) (hQ0 : ∀ q ∈ Q, 0 < q)
    (h : (∑ p ∈ P, (1 : ℚ) / p) * (∑ q ∈ Q, (1 : ℚ) / q) = 1) {r : ℕ} (hr : r ∈ Q) :
    r * ∏ t ∈ Q.erase r, t = num P ∧ r ≤ num P := by
  obtain ⟨ha, -, -⟩ := structure_thm hP hQ hP0 hQ0 h
  have hprod : r * ∏ t ∈ Q.erase r, t = ∏ t ∈ Q, t := mul_prod_erase Q (fun t => t) hr
  refine ⟨by rw [hprod, ha], ?_⟩
  rw [ha, ← hprod]
  exact Nat.le_mul_of_pos_right r (prod_pos fun t ht => hQ0 t (mem_of_mem_erase ht))

end Erdos307
