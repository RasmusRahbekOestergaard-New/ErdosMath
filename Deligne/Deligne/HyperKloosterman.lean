module

public import Mathlib.NumberTheory.GaussSum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The hyper-Kloosterman sum Kl₃ and Deligne's bound

For a prime `p` and `a ∈ 𝔽_p^×`,

  Kl₃(a; p) = ∑_{x y z = a} e((x + y + z)/p) = ∑_{x, y ∈ 𝔽_p^×} e((x + y + a/(x y))/p).

Deligne (1974/1977, *SGA 4½*, Sommes trigonométriques, Thm. 7.4) proved `|Kl₃(a; p)| ≤ 3p`.
His proof uses the Riemann hypothesis for varieties over finite fields (Weil I) and a computation
of the cohomology of the Kloosterman sheaf. It is not formalised: we state it as the named
hypothesis `DeligneKl3Bound` rather than as an `axiom`, so every theorem that uses it says so in
its statement.

`scripts/check_kl3.py` checks the bound numerically for every prime up to 1000 (largest ratio
`|Kl₃|/p ≈ 2.81`).

This bound is one of the finite-field inputs of the Type III estimate (Polymath8a, Theorem 2.8(v))
cited as Lemma 2.20 in Song–Yue's H₁ ≤ 168 paper.
-/

@[expose] public section

namespace Deligne

/-- The hyper-Kloosterman sum `Kl₃(a; p) = ∑_{x, y ∈ 𝔽_p^×} e((x + y + a x⁻¹ y⁻¹)/p)`. -/
noncomputable def hyperKloosterman3 (p : ℕ) [Fact p.Prime] (a : ZMod p) : ℂ :=
  ∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ,
    ZMod.stdAddChar ((x : ZMod p) + (y : ZMod p) + a * (((x * y)⁻¹ : (ZMod p)ˣ) : ZMod p))

/-- **Deligne's bound** for `Kl₃`, as a hypothesis: `|Kl₃(a; p)| ≤ 3p` for every prime `p` and
`a ≠ 0`. -/
def DeligneKl3Bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a : ZMod p), a ≠ 0 → ‖hyperKloosterman3 p a‖ ≤ 3 * p

/-- The trivial bound `|Kl₃(a; p)| ≤ (p - 1)²`, proved. -/
theorem norm_hyperKloosterman3_le_sq (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    ‖hyperKloosterman3 p a‖ ≤ ((p : ℝ) - 1) ^ 2 := by
  unfold hyperKloosterman3
  calc _ ≤ ∑ x : (ZMod p)ˣ, ‖∑ y : (ZMod p)ˣ,
        ZMod.stdAddChar ((x : ZMod p) + (y : ZMod p) + a * (((x * y)⁻¹ : (ZMod p)ˣ) : ZMod p))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _x : (ZMod p)ˣ, ∑ _y : (ZMod p)ˣ, (1 : ℝ) := by
        gcongr with x _
        refine (norm_sum_le _ _).trans ?_
        gcongr with y _
        exact (AddChar.norm_apply _ _).le
    _ = ((p : ℝ) - 1) ^ 2 := by
        simp [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out, sq,
          Nat.cast_sub (Fact.out : p.Prime).one_le]
        ring

end Deligne
