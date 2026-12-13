import Mathlib

/-!
# The Elliott–Halberstam conjecture

Let `π(x; q, a)` count the primes `p ≤ x` with `p ≡ a (mod q)`, and put
`E(x; q) = max_{(a, q) = 1} |π(x; q, a) − π(x) / φ(q)|`. The **Elliott–Halberstam conjecture**
[EH68] says that for every `θ < 1` and every `A > 0`,
`∑_{1 ≤ q ≤ x^θ} E(x; q) ≪_{θ, A} x / (log x)^A`.

Write `EH(θ)` for this bound at a fixed level `θ` (`EHLevel θ` below). Then

* the conjecture is `EH(θ)` for every `θ < 1` (`ElliottHalberstamConjecture`);
* the Bombieri–Vinogradov theorem (1965) is `EH(θ)` for every `θ < 1/2`
  (`BombieriVinogradovStatement`, stated here, proved in `SiegelTheorem.lean`);
* the bound fails at the endpoint, with the sum taken over all `q ≤ x`
  (`FriedlanderGranvilleStatement`). In that form the failure is elementary and is proved in
  `ElliottHalberstam/Endpoint.lean`; the theorem of Friedlander and Granville [FG89] is the much
  stronger failure already for `q ≤ x / (log x)^B`, stated there and not proved.

We also give the version with the von Mangoldt function, which is the form used in most of the
modern literature (Goldston–Pintz–Yıldırım, Maynard, Polymath 8): with
`ψ(x; q, a) = ∑_{n ≤ x, n ≡ a (q)} Λ(n)` and
`E_ψ(x; q) = max_{(a, q) = 1} |ψ(x; q, a) − ψ(x) / φ(q)|`, `EHLevelPsi θ` is the same bound for
`E_ψ`. The `ψ` form is proved equivalent to the form with `ϑ(x; q, a)` in
`ElliottHalberstam/ThetaForm.lean`, and the conjecture in the `π` form is proved equivalent to
the conjecture in the `ψ` form in `ElliottHalberstam/Equivalence.lean`
(`elliottHalberstamConjecture_iff_psi`).

## Prior art

The statement in `π` form agrees with `ElliottHalberstamConjecture.elliott_halberstam` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/Wikipedia/ElliottHalberstamConjecture.lean`, Apache 2.0); see
`elliottHalberstamConjecture_iff`, which unfolds our definition to exactly the shape of that
statement. We re-state it here so this project depends only on Mathlib.

## What is proved

Nothing here proves the conjecture, which is open. The file proves the elementary structure of
the statement: `EH(θ)` gets weaker as `θ` decreases (`EHLevel.mono`), it holds trivially for
`θ ≤ 0` (`ehLevel_of_nonpos`, where only `q = 1` contributes and `E(x; 1) = 0`), the conjecture
implies the Bombieri–Vinogradov range, and the same facts for the `ψ` form.

## References

* [EH68] P. D. T. A. Elliott and H. Halberstam, *A conjecture in prime number theory*,
  Symposia Mathematica, Vol. IV (INDAM, Rome, 1968/69), 59–72.
* [FG89] J. Friedlander and A. Granville, *Limitations to the equi-distribution of primes I*,
  Ann. of Math. (2) 129 (1989), 363–382.
-/

open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-! ### The `π` form -/

/-- `π(x; q, a)`: the number of primes `p ≤ x` with `p ≡ a (mod q)`. -/
def primeCountingMod (x q : ℕ) (a : ZMod q) : ℕ :=
  #{p ∈ Nat.primesLE x | ((p : ℕ) : ZMod q) = a}

/-- `E(x; q) = max_{(a, q) = 1} |π(x; q, a) − π(x) / φ(q)|`. -/
noncomputable def E (x q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ, |(primeCountingMod x q a : ℝ) - (Nat.primeCounting x : ℝ) / (q.totient : ℝ)|

/-- `EH(θ)`: for every `A > 0` there is `C > 0` with `∑_{1 ≤ q ≤ x^θ} E(x; q) ≤ C x / (log x)^A`
for all integers `x > 2`. -/
def EHLevel (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
    ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q ≤ C * x / Real.log x ^ A

/-- **The Elliott–Halberstam conjecture** (open): `EH(θ)` holds for every `θ < 1`. -/
def ElliottHalberstamConjecture : Prop :=
  ∀ θ : ℝ, θ < 1 → EHLevel θ

/-- **The Bombieri–Vinogradov theorem**, as a statement: `EH(θ)` holds for every `θ < 1/2`.
This is a theorem (Bombieri, A. I. Vinogradov, 1965) and it is proved in `SiegelTheorem.lean`
(`bombieriVinogradov`). -/
def BombieriVinogradovStatement : Prop :=
  ∀ θ : ℝ, θ < 1 / 2 → EHLevel θ

/-- The endpoint statement, in the shape used by formal-conjectures: the bound fails when the sum
runs over all `q ≤ x`. Proved in `ElliottHalberstam/Endpoint.lean`
(`friedlanderGranvilleStatement`); it is elementary. The actual theorem of [FG89] is
`FriedlanderGranvilleStrongStatement` there. -/
def FriedlanderGranvilleStatement : Prop :=
  ¬ ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
    ∑ q ∈ Icc 1 x, E x q ≤ C * x / Real.log x ^ A

/-- Unfolded, the conjecture has exactly the shape of
`ElliottHalberstamConjecture.elliott_halberstam` in formal-conjectures. -/
theorem elliottHalberstamConjecture_iff :
    ElliottHalberstamConjecture ↔
      ∀ θ : ℝ, θ < 1 → ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
        ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q ≤ C * x / Real.log x ^ A :=
  Iff.rfl

theorem E_nonneg (x q : ℕ) : 0 ≤ E x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- Modulo `1` every prime lies in the one residue class, so `E(x; 1) = 0`. -/
theorem E_one (x : ℕ) : E x 1 = 0 := by
  have h (a : ZMod 1) : primeCountingMod x 1 a = Nat.primeCounting x := by
    rw [primeCountingMod, filter_true_of_mem fun p _ ↦ Subsingleton.elim _ _,
      Nat.primesLE_card_eq_primeCounting]
  simp [E, h]

/-- The sum defining `EH(θ)` is monotone in `θ` (for `x ≥ 1`). -/
theorem sum_E_mono {θ θ' : ℝ} (h : θ' ≤ θ) {x : ℕ} (hx : 1 ≤ x) :
    ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ θ'⌋₊, E x q ≤ ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ ↦ E_nonneg x q
  refine Icc_subset_Icc_right (Nat.floor_le_floor ?_)
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) h

/-- `EH(θ)` implies `EH(θ')` for every `θ' ≤ θ`. -/
theorem EHLevel.mono {θ θ' : ℝ} (h : θ' ≤ θ) (hθ : EHLevel θ) : EHLevel θ' := by
  intro A hA
  obtain ⟨C, hC, hb⟩ := hθ A hA
  exact ⟨C, hC, fun x hx ↦ (sum_E_mono h (by omega)).trans (hb x hx)⟩

/-- For `θ ≤ 0`, only `q = 1` is summed, and `E(x; 1) = 0`, so `EH(θ)` holds trivially. -/
theorem ehLevel_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) : EHLevel θ := by
  intro A _
  refine ⟨1, one_pos, fun x hx ↦ ?_⟩
  have hfl : ⌊(x : ℝ) ^ θ⌋₊ ≤ 1 :=
    have h1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
    Nat.floor_le_one_of_le_one (rpow_le_one_of_one_le_of_nonpos h1 hθ)
  have hsum : ∑ q ∈ Icc 1 ⌊(x : ℝ) ^ θ⌋₊, E x q = 0 := by
    refine sum_eq_zero fun q hq ↦ ?_
    obtain rfl : q = 1 := by simp only [mem_Icc] at hq; omega
    exact E_one x
  rw [hsum]
  have : (0 : ℝ) < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  positivity

/-- The conjecture contains the Bombieri–Vinogradov range. -/
theorem ElliottHalberstamConjecture.bombieriVinogradov (h : ElliottHalberstamConjecture) :
    BombieriVinogradovStatement :=
  fun θ hθ ↦ h θ (by linarith)

/-! ### The `ψ` form -/

/-- `ψ(x; q, a) = ∑_{n ≤ x, n ≡ a (mod q)} Λ(n)`. -/
noncomputable def psiMod (x : ℝ) (q : ℕ) (a : ZMod q) : ℝ :=
  ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ((n : ℕ) : ZMod q) = a, Λ n

/-- `E_ψ(x; q) = max_{(a, q) = 1} |ψ(x; q, a) − ψ(x) / φ(q)|`. -/
noncomputable def EPsi (x : ℝ) (q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ, |psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)|

/-- `EH(θ)` in the `ψ` form: for every `A > 0` there is `C > 0` with
`∑_{1 ≤ q ≤ x^θ} E_ψ(x; q) ≤ C x / (log x)^A` for all real `x > 2`. -/
def EHLevelPsi (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
    ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPsi x q ≤ C * x / Real.log x ^ A

/-- The Elliott–Halberstam conjecture in the `ψ` form (open). -/
def ElliottHalberstamConjecturePsi : Prop :=
  ∀ θ : ℝ, θ < 1 → EHLevelPsi θ

/-- The Bombieri–Vinogradov theorem in the `ψ` form, as a statement (proved in
`SiegelTheorem.lean`, `bombieriVinogradovPsi`). -/
def BombieriVinogradovStatementPsi : Prop :=
  ∀ θ : ℝ, θ < 1 / 2 → EHLevelPsi θ

theorem EPsi_nonneg (x : ℝ) (q : ℕ) : 0 ≤ EPsi x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

theorem EPsi_one (x : ℝ) : EPsi x 1 = 0 := by
  have h (a : ZMod 1) : psiMod x 1 a = Chebyshev.psi x := by
    rw [psiMod, filter_true_of_mem fun p _ ↦ Subsingleton.elim _ _, Chebyshev.psi]
  simp [EPsi, h]

theorem sum_EPsi_mono {θ θ' : ℝ} (h : θ' ≤ θ) {x : ℝ} (hx : 1 ≤ x) :
    ∑ q ∈ Icc 1 ⌊x ^ θ'⌋₊, EPsi x q ≤ ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPsi x q :=
  sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right (Nat.floor_le_floor (rpow_le_rpow_of_exponent_le hx h)))
    fun q _ _ ↦ EPsi_nonneg x q

theorem EHLevelPsi.mono {θ θ' : ℝ} (h : θ' ≤ θ) (hθ : EHLevelPsi θ) : EHLevelPsi θ' := by
  intro A hA
  obtain ⟨C, hC, hb⟩ := hθ A hA
  exact ⟨C, hC, fun x hx ↦ (sum_EPsi_mono h (by linarith)).trans (hb x hx)⟩

theorem ehLevelPsi_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) : EHLevelPsi θ := by
  intro A _
  refine ⟨1, one_pos, fun x hx ↦ ?_⟩
  have hfl : ⌊x ^ θ⌋₊ ≤ 1 :=
    Nat.floor_le_one_of_le_one (rpow_le_one_of_one_le_of_nonpos (by linarith) hθ)
  have hsum : ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPsi x q = 0 := by
    refine sum_eq_zero fun q hq ↦ ?_
    obtain rfl : q = 1 := by simp only [mem_Icc] at hq; omega
    exact EPsi_one x
  rw [hsum]
  have : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have : (0 : ℝ) < x := by linarith
  positivity

theorem ElliottHalberstamConjecturePsi.bombieriVinogradov (h : ElliottHalberstamConjecturePsi) :
    BombieriVinogradovStatementPsi :=
  fun θ hθ ↦ h θ (by linarith)

end ElliottHalberstam
