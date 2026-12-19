module

public import Deligne.Polymath8aSection6
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Finite-field inputs behind Lemmas 2.38 and 2.39 of the H₁ ≤ 168 paper

Song–Yue's Lemma 2.39 (Type III above level 0.5182) cites their 176 paper, Lemma 3.7(b), which
cites Sharifi's Type III companion, Theorem 1.1. Lemma 2.38 (triply dense moduli) cites the 176
paper, Lemma 3.10(c), which cites Sharifi's incidence companion. Sharifi's 182 paper (§13.1)
and its Lean development [romyar1/prime-gaps-lean](https://github.com/romyar1/prime-gaps-lean)
(`docs/assumptions.md`) list the finite-field inputs of those companions:

1. `|Kl₃(c)| ≤ 3` (normalised), Katz, *GKM*, Thm 4.1.1. This is `DeligneKl3Bound`.
2. the two-Kloosterman correlation `|∑_{t ≠ 0, -1} Kl₂(A/t) Kl₂(B/(t+1))| ≤ 8 p √p`
   (Fouvry–Kowalski–Michel, Prop. 2);
3. the rank-four bound `|∑_{u,v,w ≠ 0} e((u + v + w + c/(uvw))/p)| ≤ 4 p √p` (Deligne; Katz,
   Thm 4.1.1);
4. the *finite-exceptional four-cycle Fourier estimate* (Sharifi's Type III companion,
   Prop. 3.1; Song–Yue 176, Thm A.1). This is new and unrefereed. Its proof uses the six
   operations, Laumon's local Fourier transforms, Weil II and quantitative sheaf theory.

They are restated here in this folder's conventions as named hypotheses (`Prop`s, not axioms).
The four-cycle statement follows `PrimeGap182.TypeIII.LocalFourierHypothesis` in Sharifi's
development. `scripts/check_sharifi_inputs.py` and `scripts/check_fourcycle.py` check them
numerically.
-/

@[expose] public section

namespace Deligne

open ZMod

/-- The raw Kloosterman sum `Kl₂(c) = ∑_{u ≠ 0} e((u + c/u)/p)`. -/
noncomputable def kl2Raw (p : ℕ) [Fact p.Prime] (c : ZMod p) : ℂ :=
  ∑ u : (ZMod p)ˣ, stdAddChar ((u : ZMod p) + c * ((u⁻¹ : (ZMod p)ˣ) : ZMod p))

/-- **Fouvry–Kowalski–Michel, Proposition 2**, in raw form: for `A, B ≠ 0`,
`|∑_{t ≠ 0, -1} Kl₂(A/t) Kl₂(B/(t+1))| ≤ 8 p √p`. -/
def FKMCorrelationBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : ZMod p), A ≠ 0 → B ≠ 0 →
    ‖∑ t : ZMod p,
        if t = 0 ∨ t + 1 = 0 then 0 else kl2Raw p (A / t) * kl2Raw p (B / (t + 1))‖ ≤
      8 * p * Real.sqrt p

/-- The raw rank-four Kloosterman sum `∑_{u,v,w ≠ 0} e((u + v + w + c/(uvw))/p)`. -/
noncomputable def kl4Raw (p : ℕ) [Fact p.Prime] (c : ZMod p) : ℂ :=
  ∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ, ∑ w : (ZMod p)ˣ,
    stdAddChar ((u : ZMod p) + (v : ZMod p) + (w : ZMod p) +
      c * (((u * v * w)⁻¹ : (ZMod p)ˣ) : ZMod p))

/-- **Deligne's bound for `Kl₄`**: `|Kl₄(c)| ≤ 4 p^{3/2}` for `c ≠ 0`. -/
def DeligneKl4Bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (c : ZMod p), c ≠ 0 → ‖kl4Raw p c‖ ≤ 4 * p * Real.sqrt p

/-- The pair correlation `C(A, B, c) = ∑_{h ≠ 0} Kl₃(Ah) conj(Kl₃(Bh)) e(ch/p)`. -/
noncomputable def kl3Correlation (p : ℕ) [Fact p.Prime] (A B c : ZMod p) : ℂ :=
  ∑ h : (ZMod p)ˣ, normKl3 p (A * (h : ZMod p)) * starRingEnd ℂ (normKl3 p (B * (h : ZMod p))) *
    stdAddChar (c * (h : ZMod p))

/-- The corner kernel `K_{m n}(r₁, r₂) = C(α r₂/(m r₁²), α r₁/(n r₂²), 1)`, zero off the torus. -/
noncomputable def cornerKernel (p : ℕ) [Fact p.Prime] (α m n r₁ r₂ : ZMod p) : ℂ :=
  if r₁ = 0 ∨ r₂ = 0 then 0
  else kl3Correlation p (α * r₂ / (m * r₁ ^ 2)) (α * r₁ / (n * r₂ ^ 2)) 1

/-- The four-cycle `K_{mn} conj(K_{m'n}) K_{m'n'} conj(K_{mn'})`. -/
noncomputable def fourCycle (p : ℕ) [Fact p.Prime] (α m m' n n' r₁ r₂ : ZMod p) : ℂ :=
  cornerKernel p α m n r₁ r₂ * starRingEnd ℂ (cornerKernel p α m' n r₁ r₂) *
    cornerKernel p α m' n' r₁ r₂ * starRingEnd ℂ (cornerKernel p α m n' r₁ r₂)

/-- Its unnormalised Fourier transform `∑_{r₁, r₂} W(r₁, r₂) e((h r₁ + k r₂)/p)`. -/
noncomputable def fourCycleFourier (p : ℕ) [Fact p.Prime] (α m m' n n' h k : ZMod p) : ℂ :=
  ∑ r₁ : ZMod p, ∑ r₂ : ZMod p, fourCycle p α m m' n n' r₁ r₂ * stdAddChar (h * r₁ + k * r₂)

open scoped Classical in
/-- **The finite-exceptional four-cycle estimate** (Sharifi, Type III companion, Prop. 3.1;
Song–Yue 176, Thm A.1). There are `C`, `D`, `p₀` such that for every prime `p > p₀` and nonzero
`α, m, m', n, n'`:
* if `m ≠ m'` and `n ≠ n'`, then outside a set `Z` of at most `D` frequencies
  `|Ŵ(h, k)| ≤ C p³`, and `|Ŵ| ≤ C p³ (1 + √p)` on `Z`;
* if `m = m'` or `n = n'`, the same holds with `Z` replaced by the zero set of a nonzero
  polynomial of degree at most `D` (over `𝔽̄_p`), plus an extra `C p⁴` at the origin. -/
def FourCycleFourierBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ D p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∀ α m m' n n' : ZMod p, α ≠ 0 → m ≠ 0 → m' ≠ 0 → n ≠ 0 → n' ≠ 0 →
      ((m ≠ m' ∧ n ≠ n') →
        ∃ Z : Finset (ZMod p × ZMod p), Z.card ≤ D ∧ ∀ h k : ZMod p,
          ‖fourCycleFourier p α m m' n n' h k‖ ≤
            C * (p : ℝ) ^ 3 * (1 + Real.sqrt p * if (h, k) ∈ Z then 1 else 0)) ∧
      ((m = m' ∨ n = n') →
        ∃ P : MvPolynomial (Fin 2) (AlgebraicClosure (ZMod p)), P ≠ 0 ∧ P.totalDegree ≤ D ∧
          ∀ h k : ZMod p,
            ‖fourCycleFourier p α m m' n n' h k‖ ≤
              C * (p : ℝ) ^ 3 *
                (1 + Real.sqrt p *
                    (if MvPolynomial.eval ![algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) h,
                        algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) k] P = 0 then 1 else 0) +
                  (p : ℝ) * if h = 0 ∧ k = 0 then 1 else 0))

/-- The finite-field inputs of Sharifi's incidence and Type III companions, as used through
Song–Yue's Lemmas 2.38 and 2.39. -/
def SharifiFiniteFieldInputs : Prop :=
  DeligneKl3Bound ∧ FKMCorrelationBound ∧ DeligneKl4Bound ∧ FourCycleFourierBound

/-- Every finite-field input of the H₁ ≤ 168 paper identified so far: Polymath8a's black boxes
and Sharifi's. The Deligne input of Lemma 2.37 (Maynard, *Large moduli III*, Lemma 14.1)
follows from Polymath8a's: see `maynardLemma141_of_polymath8a`. -/
def Gaps168FiniteFieldInputs : Prop :=
  Polymath8aDeligneInputs ∧ SharifiFiniteFieldInputs

end Deligne
