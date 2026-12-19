module

public import Deligne.HyperKloosterman

/-!
# The finite-field black boxes of Polymath8a, Section 6

Polymath8a (*New equidistribution estimates of Zhang type*, arXiv:1402.0811v3, §6, p. 60) says
that the only Deligne-level inputs of its distribution estimates are the bounds for complete sums
in **Proposition 6.11** and **Theorem 6.17**: "it is possible to ignore all references to sheaves,
if one accepts the estimates on complete multi-dimensional exponential sums in Proposition 6.11
and Theorem 6.17 as 'black boxes'". Everything else (Corollaries 6.24 and 6.26) follows by
completion of sums and the q-van der Corput method.

* Proposition 6.11 (with `m = 3`) feeds Lemma 6.25 and Corollary 6.26, hence the Type III
  estimate, Theorem 2.8(v). Song–Yue's Lemma 2.20 cites it.
* Theorem 6.17 feeds Corollary 6.24, hence the Type I estimate on triply densely divisible moduli,
  Theorem 2.8(iii). Song–Yue's Lemmas 2.8 and 2.17 with `r = 3` cite it (through the OpenAI
  preprint).

The paper's bounds are `≪ p^{1/2}` with an absolute but unspecified constant, so each hypothesis
below says "there is a constant `C`". They are `Prop`s, not axioms. `scripts/check_section6.py`
checks them numerically.

Normalisations follow the paper: `Kl₃(x; p) = p⁻¹ ∑_{y₁y₂y₃ = x} ψ(y₁ + y₂ + y₃)` (so `|Kl₃| ≤ 3`
is Deligne's bound, Remark 6.10) and `K_f` as in (6.15). The additive character is
`ψ(x) = e(x/p)`; every non-trivial additive character of `𝔽_p` is `x ↦ ψ(c x)` for some `c ≠ 0`.
-/

@[expose] public section

namespace Deligne

open ZMod

/-- The normalised hyper-Kloosterman sum `Kl₃(x; p) = p⁻¹ ∑_{y₁ y₂ y₃ = x} e((y₁ + y₂ + y₃)/p)`,
for `x ≠ 0` (Polymath8a (6.10) with `m = 3`). -/
noncomputable def normKl3 (p : ℕ) [Fact p.Prime] (x : ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * hyperKloosterman3 p x

/-- **Polymath8a, Proposition 6.11, (6.11)** with `m = 3`: for every `b`,
`|∑_{x ∈ 𝔽_p^×} Kl₃(x; p) e(bx/p)| ≪ p^{1/2}`. This case follows from Weil's bound for
Kloosterman sums alone: it is proved, with `C = 3`, as `Deligne.polymath8aProp611a`. -/
def Polymath8aProp611a : Prop :=
  ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime] (b : ZMod p),
    ‖∑ x : (ZMod p)ˣ, normKl3 p x * stdAddChar (b * (x : ZMod p))‖ ≤ C * Real.sqrt p

/-- **Polymath8a, Proposition 6.11, (6.12)** with `m = 3`: for `a ∈ 𝔽_p^×` and `b ∈ 𝔽_p` with
`a ≠ 1` or `b ≠ 0`, `|∑_{x ∈ 𝔽_p^×} Kl₃(x; p) conj(Kl₃(ax; p)) e(bx/p)| ≪ p^{1/2}`.
Its proof uses Katz's theorem that the Kloosterman sheaf has monodromy `SL₃`. -/
def Polymath8aProp611b : Prop :=
  ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime] (a : (ZMod p)ˣ) (b : ZMod p), (a ≠ 1 ∨ b ≠ 0) →
    ‖∑ x : (ZMod p)ˣ,
        normKl3 p x * starRingEnd ℂ (normKl3 p ((a : ZMod p) * x)) *
          stdAddChar (b * (x : ZMod p))‖ ≤
      C * Real.sqrt p

/-- The sum `K_f(x; p)` of Polymath8a (6.15), for `f(X, Y) = 1/((Y + aX + b)(Y + cX + d)) + eY`:
`K_f(x; p) = -p^{-1/2} ∑_{y : (y + ax + b)(y + cx + d) ≠ 0} ψ(f(x, y))`. -/
noncomputable def kf (p : ℕ) [Fact p.Prime] (a b c d e x : ZMod p) : ℂ :=
  -(Real.sqrt p : ℂ)⁻¹ * ∑ y : ZMod p,
    if (y + a * x + b) * (y + c * x + d) = 0 then 0
    else stdAddChar (((y + a * x + b) * (y + c * x + d))⁻¹ + e * y)

/-- **Polymath8a, Theorem 6.17, (6.17)**: for `a ≠ c` and every `h`,
`|∑_{x ∈ 𝔽_p} K_f(x; p) e(hx/p)| ≪ p^{1/2}`, with an absolute constant. -/
def Polymath8aThm617a : Prop :=
  ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime] (a b c d e h : ZMod p), a ≠ c →
    ‖∑ x : ZMod p, kf p a b c d e x * stdAddChar (h * x)‖ ≤ C * Real.sqrt p

/-- **Polymath8a, Theorem 6.17, (6.18)**: for `a ≠ c` and `(h, l) ≠ (0, 0)`,
`|∑_{x ∈ 𝔽_p} K_f(x; p) conj(K_f(x + l; p)) e(hx/p)| ≪ p^{1/2}`, with an absolute constant.
Its proof uses the Fourier transform of `K_f`, which is a pull-back of the Kloosterman sheaf
`Kl₃`, and Katz's monodromy theorem. -/
def Polymath8aThm617b : Prop :=
  ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime] (a b c d e h l : ZMod p), a ≠ c → (h ≠ 0 ∨ l ≠ 0) →
    ‖∑ x : ZMod p,
        kf p a b c d e x * starRingEnd ℂ (kf p a b c d e (x + l)) * stdAddChar (h * x)‖ ≤
      C * Real.sqrt p

/-- The finite-field inputs of Polymath8a's Theorem 2.8(iii) and (v) that remain unproved:
Deligne's bound for `Kl₃` (Remark 6.10), (6.12), (6.17) and (6.18). The remaining input, (6.11),
is proved (`Deligne.polymath8aProp611a`). -/
def Polymath8aDeligneInputs : Prop :=
  DeligneKl3Bound ∧ Polymath8aProp611b ∧ Polymath8aThm617a ∧ Polymath8aThm617b

end Deligne
