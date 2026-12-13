import Mathlib

/-!
# Erdős Problem 1188: the formal-conjectures statement

This file copies, word for word, the definitions and the statement `erdos_1188` of
[`FormalConjectures/ErdosProblems/1188.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1188.lean)
(Apache 2.0, The Formal Conjectures Authors). Only the `module`/`public` header and the
`category` attribute, which need the formal-conjectures library, are left out, so that the
file needs nothing but Mathlib.
-/

namespace Erdos1188

open Filter
open scoped Topology

/-- A congruence class `(n, a)` represents `a (mod n)`. -/
abbrev CongruenceClass := ℕ × ℕ

/-- The modulus is `> 1` and the residue is reduced. -/
def ValidClass (c : CongruenceClass) : Prop := 2 ≤ c.1 ∧ c.2 < c.1

/-- `z` lies in the class `(n, a)`. -/
def Satisfies (z : ℤ) (c : CongruenceClass) : Prop := z % (c.1 : ℤ) = (c.2 : ℤ)

/-- Every integer satisfies some congruence of `S`. -/
def Covers (S : Finset CongruenceClass) : Prop := ∀ z : ℤ, ∃ c ∈ S, Satisfies z c

/-- No two classes of `S` share a modulus. -/
def HasDistinctModuli (S : Finset CongruenceClass) : Prop :=
  ∀ ⦃c₁⦄, c₁ ∈ S → ∀ ⦃c₂⦄, c₂ ∈ S → c₁.1 = c₂.1 → c₁ = c₂

/-- A minimal distinct covering system: valid classes with distinct moduli that
cover `ℤ`, with no proper subset already covering. -/
def IsMinimalDistinctCoveringSystem (S : Finset CongruenceClass) : Prop :=
  (∀ c ∈ S, ValidClass c) ∧ HasDistinctModuli S ∧ Covers S ∧
    ∀ T : Finset CongruenceClass, T ⊂ S → ¬ Covers T

/-- All classes `(n, a)` with `2 ≤ n ≤ x` and `a < n`. -/
def ClassesUpTo (x : ℕ) : Finset CongruenceClass :=
  (Finset.Icc 2 x).biUnion fun n => (Finset.range n).image fun a => (n, a)

open scoped Classical in
/-- `F(x)`: the number of minimal distinct covering systems all of whose moduli
lie in `[1, x]`. -/
noncomputable def coveringCount (x : ℕ) : ℕ :=
  ((ClassesUpTo x).powerset.filter IsMinimalDistinctCoveringSystem).card

/-- The statement `erdos_1188` of formal-conjectures (proved in `Erdos1188.Solution`). -/
def Statement : Prop :=
  Tendsto (fun x : ℕ => Real.log (Real.log (coveringCount x : ℝ)) / Real.log (x : ℝ))
    atTop (𝓝 1)

end Erdos1188
