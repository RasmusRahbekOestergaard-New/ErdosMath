/-
The Barban–Davenport–Halberstam theorem.
-/
import ElliottHalberstam.Reduction
import ElliottHalberstam.SiegelTheorem

/-!
# The Barban–Davenport–Halberstam theorem

The mean square of the error in the prime number theorem for arithmetic progressions, summed over
all moduli `q ≤ Q` and all reduced residues `a` mod `q`:

`V(x, Q) = ∑_{q ≤ Q} ∑_{(a, q) = 1} (ψ(x; q, a) − ψ(x)/φ(q))²` (`varianceBDH`).

**Theorem** (`barbanDavenportHalberstam`). For every `A > 0` there is `C` with
`V(x, Q) ≤ C (x Q log x + x² / (log x)^A)` for all `x > 2` and `Q ≤ x`. In particular
`V(x, Q) ≪_A x Q log x` for `x / (log x)^A ≤ Q ≤ x` (`barbanDavenportHalberstam_range`).

The proof is the classical one (Davenport, *Multiplicative Number Theory*, ch. 29), with the same
inputs as Bombieri–Vinogradov in this folder:

1. Parseval for the characters mod `q` (`sum_units_sq_eq`): `φ(q) ∑_a (ψ(x; q, a) − ψ(x)/φ(q))²`
   equals `∑_χ |ψ(x, χ) − [χ = χ₀] ψ(x)|²`.
2. Passing to primitive characters and grouping by conductor `d`, with `q = d k`
   (`sum_divisors_weight_le'`).
3. Moduli `d ≤ (log x)^B`: the Siegel–Walfisz theorem (`siegelWalfiszChar_of_siegel siegel`).
4. Moduli `d > (log x)^B`: the large sieve for characters (`largeSieve_characters`) and partial
   summation in `d` (`sum_Ioc_div_le`), together with Chebyshev's bound `ψ(x) ≪ x` from Mathlib
   and `∑_k 1/(k φ(k)) < ∞`.

The main term is `ψ(x)/φ(q)`, not `x/φ(q)`: the two forms differ by the prime number theorem with
a `(log x)^{-A}` error term, which is not used here (and not in Mathlib).
-/

open Finset ArithmeticFunction

namespace ElliottHalberstam

open scoped Classical

/-- `V(x, Q) = ∑_{q ≤ Q} ∑_{(a, q) = 1} (ψ(x; q, a) − ψ(x)/φ(q))²`. -/
noncomputable def varianceBDH (x : ℝ) (Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, ∑ a ∈ range q with Nat.Coprime a q,
    (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2

/-- **The Barban–Davenport–Halberstam theorem**, as a statement: for every `A > 0` there is `C`
with `V(x, Q) ≤ C (x Q log x + x² / (log x)^A)` for all real `x > 2` and natural `Q ≤ x`. -/
def BarbanDavenportHalberstamStatement : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ Q : ℕ, (Q : ℝ) ≤ x →
    varianceBDH x Q ≤ C * (x * Q * Real.log x + x ^ 2 / Real.log x ^ A)

/-! ### Step 1: Parseval for one modulus -/

/-- `∑_{a mod q} χ(a) ψ(x; q, a) = ψ(x, χ)`. -/
theorem sum_char_mul_psiMod {q : ℕ} [NeZero q] (x : ℝ) (χ : DirichletCharacter ℂ q) :
    ∑ j : ZMod q, χ j * (psiMod x q j : ℂ) = psiChar x χ := by
  classical
  simp only [psiMod, Complex.ofReal_sum, sum_filter, mul_sum]
  rw [sum_comm, psiChar]
  refine sum_congr rfl fun n _ ↦ ?_
  simp only [apply_ite (fun t : ℝ ↦ (t : ℂ)), Complex.ofReal_zero, mul_ite, mul_zero]
  rw [sum_ite_eq]
  simp [mul_comm]

/-- The coefficient `c_χ = ψ(x, χ) − [χ = χ₀] ψ(x)`. -/

noncomputable def bdhCoeff (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  psiChar x χ - if χ = 1 then (Chebyshev.psi x : ℂ) else 0

/-- `∑_{a mod q} χ(a) (ψ(x; q, a) − ψ(x)/φ(q)) = c_χ`. -/

theorem sum_char_mul_dev {q : ℕ} [NeZero q] (x : ℝ) (χ : DirichletCharacter ℂ q) :
    ∑ j : ZMod q, χ j * ((psiMod x q j : ℂ) - (Chebyshev.psi x : ℂ) / q.totient) =
      bdhCoeff x χ := by
  classical
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  simp only [mul_sub, sum_sub_distrib, sum_char_mul_psiMod, bdhCoeff, ← sum_mul]
  congr 1
  split_ifs with h
  · subst h
    rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
    field_simp
  · rw [MulChar.sum_eq_zero_of_ne_one h, zero_mul]

/-- **Parseval**: `φ(q) ∑_{(a, q) = 1} (ψ(x; q, a) − ψ(x)/φ(q))² = ∑_χ |c_χ|²`. -/
theorem sum_units_sq_eq {q : ℕ} [NeZero q] (x : ℝ) :
    (q.totient : ℝ) * ∑ a ∈ range q with Nat.Coprime a q,
        (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2 =
      ∑ χ : DirichletCharacter ℂ q, ‖bdhCoeff x χ‖ ^ 2 := by
  classical
  have h := sum_characters_normSq (q := q)
    (fun j ↦ (psiMod x q j : ℂ) - (Chebyshev.psi x : ℂ) / q.totient)
  simp only [sum_char_mul_dev] at h
  rw [h, ← sum_isUnit_eq (fun j : ZMod q ↦ (psiMod x q j - Chebyshev.psi x / (q.totient : ℝ)) ^ 2)]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-- One modulus: `∑_a (ψ(x; q, a) − ψ(x)/φ(q))² ≤ (2/φ(q)) ∑_{χ ≠ χ₀} |ψ(x, χ*)|² + 2 T²`, where
`T = ∑_{n ≤ x, (n, q) > 1} Λ(n)`. -/

theorem sum_units_sq_le {q : ℕ} [NeZero q] (x : ℝ) :
    ∑ a ∈ range q with Nat.Coprime a q,
        (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2 ≤
      2 * ((q.totient : ℝ))⁻¹ *
          ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)),
            ‖psiChar x χ.primitiveCharacter‖ ^ 2 +
        2 * (∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n) ^ 2 := by
  classical
  set T := ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n with hT
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have hcard : (((univ.erase (1 : DirichletCharacter ℂ q)).card : ℕ) : ℝ) + 1 = q.totient := by
    have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [Nat.card_eq_fintype_card] at h
    rw [card_erase_of_mem (mem_univ _), card_univ, h]
    have : 1 ≤ q.totient := Nat.totient_pos.2 (NeZero.pos q)
    push_cast [Nat.cast_sub this]
    ring
  have h1 : ‖bdhCoeff x (1 : DirichletCharacter ℂ q)‖ ^ 2 ≤ T ^ 2 := by
    have := norm_psiChar_one_sub_le q x
    rw [bdhCoeff, if_pos rfl]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have h2 : ∀ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)),
      ‖bdhCoeff x χ‖ ^ 2 ≤ 2 * ‖psiChar x χ.primitiveCharacter‖ ^ 2 + 2 * T ^ 2 := by
    intro χ hχ
    rw [bdhCoeff, if_neg (mem_erase.1 hχ).1, sub_zero]
    have h := norm_psiChar_sub_primitive_le χ x
    have h' : ‖psiChar x χ‖ ≤ ‖psiChar x χ.primitiveCharacter‖ + T := by
      have := norm_sub_norm_le (psiChar x χ) (psiChar x χ.primitiveCharacter)
      linarith
    nlinarith [norm_nonneg (psiChar x χ), norm_nonneg (psiChar x χ.primitiveCharacter),
      sq_nonneg (‖psiChar x χ.primitiveCharacter‖ - T)]
  have key : (q.totient : ℝ) *
      ∑ a ∈ range q with Nat.Coprime a q,
        (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2 ≤
      2 * ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)),
        ‖psiChar x χ.primitiveCharacter‖ ^ 2 + (q.totient : ℝ) * (2 * T ^ 2) := by
    rw [sum_units_sq_eq, ← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q))]
    have h3 := sum_le_sum h2
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h3
    have e : (q.totient : ℝ) * (2 * T ^ 2) =
        ((univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) * (2 * T ^ 2) + 2 * T ^ 2 := by
      rw [← hcard]; ring
    nlinarith [sq_nonneg T]
  have : ∑ a ∈ range q with Nat.Coprime a q,
        (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2 ≤
      ((q.totient : ℝ))⁻¹ * (2 * ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)),
        ‖psiChar x χ.primitiveCharacter‖ ^ 2 + (q.totient : ℝ) * (2 * T ^ 2)) := by
    rw [inv_mul_eq_div, le_div_iff₀ hφ, mul_comm]; exact key
  rw [mul_add, inv_mul_cancel_left₀ hφ.ne'] at this
  linarith

/-! ### Step 2: grouping the moduli `q = d k` by conductor `d` -/

/-- `∑_{q ≤ Q, d ∣ q} g(q) = ∑_{k ≤ Q/d} g(d k)`. -/
theorem sum_multiples_eq {d : ℕ} (hd : 0 < d) (Q : ℕ) (g : ℕ → ℝ) :
    ∑ q ∈ Icc 1 Q with d ∣ q, g q = ∑ k ∈ Icc 1 (Q / d), g (d * k) := by
  refine sum_nbij' (fun q ↦ q / d) (fun k ↦ d * k) (fun q hq ↦ ?_) (fun k hk ↦ ?_)
    (fun q hq ↦ ?_) (fun k _ ↦ ?_) (fun q hq ↦ ?_)
  · simp only [mem_filter, mem_Icc] at hq ⊢
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hq.2) hd, Nat.div_le_div_right hq.1.2⟩
  · simp only [mem_filter, mem_Icc] at hk ⊢
    refine ⟨⟨Nat.mul_pos hd hk.1, ?_⟩, dvd_mul_right d k⟩
    calc d * k ≤ d * (Q / d) := Nat.mul_le_mul_left d hk.2
      _ ≤ Q := Nat.mul_div_le Q d
  · simp only [mem_filter, mem_Icc] at hq
    exact Nat.mul_div_cancel' hq.2
  · exact Nat.mul_div_cancel_left k hd
  · simp only [mem_filter, mem_Icc] at hq
    rw [Nat.mul_div_cancel' hq.2]

/-- Interchanging the sum over moduli `q ≤ Q` and over their divisors `d ≥ 2`, keeping the
cofactor `k = q/d`:
`∑_{q ≤ Q} (1/φ(q)) ∑_{d ∣ q, d ≥ 2} P(d) ≤ ∑_{k ≤ Q} (1/φ(k)) ∑_{2 ≤ d ≤ Q/k} P(d)/φ(d)`. -/
theorem sum_divisors_weight_le' (Q : ℕ) (P : ℕ → ℝ) (hP : ∀ d, 0 ≤ P d) :
    ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ * ∑ d ∈ q.divisors with 2 ≤ d, P d ≤
      ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ *
        ∑ d ∈ Icc 2 (Q / k), ((d.totient : ℝ))⁻¹ * P d := by
  simp_rw [mul_sum]
  rw [sum_comm' (t' := Icc 2 Q) (s' := fun d ↦ (Icc 1 Q).filter (d ∣ ·))
    (f := fun q d ↦ ((q.totient : ℝ))⁻¹ * P d)]
  swap
  · intro q d
    simp only [mem_Icc, mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨hdq, _⟩, hd⟩
      exact ⟨⟨⟨h1, h2⟩, hdq⟩, hd, (Nat.le_of_dvd (by omega) hdq).trans h2⟩
    · rintro ⟨⟨⟨h1, h2⟩, hdq⟩, hd, _⟩
      exact ⟨⟨h1, h2⟩, ⟨hdq, by omega⟩, hd⟩
  calc ∑ d ∈ Icc 2 Q, ∑ q ∈ Icc 1 Q with d ∣ q, ((q.totient : ℝ))⁻¹ * P d
      = ∑ d ∈ Icc 2 Q, ∑ k ∈ Icc 1 (Q / d), (((d * k).totient : ℝ))⁻¹ * P d := by
        refine sum_congr rfl fun d hd ↦ ?_
        exact sum_multiples_eq (by have := (mem_Icc.1 hd).1; omega) Q
          (fun q ↦ ((q.totient : ℝ))⁻¹ * P d)
    _ ≤ ∑ d ∈ Icc 2 Q, ∑ k ∈ Icc 1 (Q / d),
          ((k.totient : ℝ))⁻¹ * (((d.totient : ℝ))⁻¹ * P d) := by
        refine sum_le_sum fun d hd ↦ sum_le_sum fun k hk ↦ ?_
        have hd1 : 0 < d := by have := (mem_Icc.1 hd).1; omega
        have hk1 : 0 < k := (mem_Icc.1 hk).1
        have hφd : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 hd1
        have hφk : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.2 hk1
        rw [← mul_assoc, ← mul_inv, mul_comm (k.totient : ℝ)]
        refine mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ?_) (hP d)
        exact_mod_cast Nat.totient_super_multiplicative d k
    _ = _ := by
        refine sum_comm' fun d k ↦ ?_
        simp only [mem_Icc]
        constructor
        · rintro ⟨⟨h2, hdQ⟩, hk1, hk⟩
          have := (Nat.le_div_iff_mul_le (by omega)).1 hk
          refine ⟨⟨h2, (Nat.le_div_iff_mul_le hk1).2 (by linarith)⟩, hk1, ?_⟩
          nlinarith
        · rintro ⟨⟨h2, hd⟩, hk1, hkQ⟩
          have := (Nat.le_div_iff_mul_le hk1).1 hd
          refine ⟨⟨h2, by nlinarith⟩, hk1, (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)⟩

/-! ### Step 3: partial summation against `1/d` -/

/-- `∑_{Q₁ < d ≤ R} 1/(d(d+1))`, telescoped. -/
theorem sum_Ico_inv_mul_succ {Q₁ : ℕ} (hQ₁ : 1 ≤ Q₁) {R : ℕ} (hR : Q₁ ≤ R) :
    ∑ d ∈ Ico Q₁ R, (1 : ℝ) / ((d : ℝ) * (d + 1)) = 1 / Q₁ - 1 / R := by
  induction R, hR using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ico_succ_top hn, ih]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hQ₁.trans hn
    push_cast
    field_simp
    ring

/-- **Partial summation.** If `a ≥ 0` and `∑_{d ≤ r} a(d) ≤ α + β r²` for every `r`, then
`∑_{Q₁ < d ≤ R} a(d)/d ≤ 2α/Q₁ + 2βR`. -/
theorem sum_Ioc_div_le (a : ℕ → ℝ) (ha : ∀ d, 0 ≤ a d) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hL : ∀ r : ℕ, ∑ d ∈ Icc 1 r, a d ≤ α + β * (r : ℝ) ^ 2) {Q₁ : ℕ} (hQ₁ : 1 ≤ Q₁) (R : ℕ) :
    ∑ d ∈ Ioc Q₁ R, a d / d ≤ 2 * α / Q₁ + 2 * β * R := by
  set L : ℕ → ℝ := fun r ↦ ∑ d ∈ Icc 1 r, a d with hLdef
  have hQ₁r : (1 : ℝ) ≤ Q₁ := by exact_mod_cast hQ₁
  rcases lt_or_ge R Q₁ with hR | hR
  · rw [Ioc_eq_empty (by omega), sum_empty]
    positivity
  have hRr : (Q₁ : ℝ) ≤ R := by exact_mod_cast hR
  -- the exact summation by parts identity
  have hid : ∀ n, Q₁ ≤ n → ∑ d ∈ Ioc Q₁ n, a d / d + L Q₁ / Q₁ =
      L n / n + ∑ d ∈ Ico Q₁ n, L d / ((d : ℝ) * (d + 1)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ioc_succ_top hn, sum_Ico_succ_top hn]
      have hLs : L (n + 1) = L n + a (n + 1) := by
        simp only [hLdef]; rw [sum_Icc_succ_top (by omega)]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hQ₁.trans hn
      rw [hLs]
      have e := ih
      push_cast
      field_simp
      field_simp at e
      nlinarith [e]
  have h1 := hid R hR
  have hLQ : 0 ≤ L Q₁ / Q₁ := div_nonneg (sum_nonneg fun d _ ↦ ha d) (by positivity)
  have h2 : L R / R ≤ α / Q₁ + β * R := by
    have hR0 : (0 : ℝ) < R := by linarith
    rw [div_le_iff₀ hR0]
    have := hL R
    have : α / Q₁ * R ≥ α := by
      rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left hRr hα
    nlinarith
  have h3 : ∑ d ∈ Ico Q₁ R, L d / ((d : ℝ) * (d + 1)) ≤
      ∑ d ∈ Ico Q₁ R, (α * (1 / ((d : ℝ) * (d + 1))) + β) := by
    refine sum_le_sum fun d hd ↦ ?_
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hQ₁.trans (mem_Ico.1 hd).1
    have hpos : (0 : ℝ) < d * (d + 1) := by positivity
    rw [div_le_iff₀ hpos, add_mul, mul_assoc, one_div, inv_mul_cancel₀ hpos.ne', mul_one]
    have := hL d
    nlinarith
  rw [sum_add_distrib, ← mul_sum, sum_Ico_inv_mul_succ hQ₁ hR, sum_const, Nat.card_Ico,
    nsmul_eq_mul] at h3
  have h4 : ((R - Q₁ : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.sub_le R Q₁
  have h5 : α * (1 / Q₁ - 1 / R) ≤ α / Q₁ := by
    have : 0 ≤ α * (1 / (R : ℝ)) := by positivity
    rw [mul_sub]; linarith [show α * (1 / (Q₁ : ℝ)) = α / Q₁ by ring]
  have h6 := mul_le_mul_of_nonneg_right h4 hβ
  have e : 2 * α / Q₁ + 2 * β * R = (α / Q₁ + β * R) + (α / Q₁ + R * β) := by ring
  linarith

/-! ### Step 4: the large sieve for `Λ` -/

theorem sum_Ioc_zero_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, f n = ∑ n ∈ range N, f (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Ioc_succ_top (Nat.zero_le N), ih, sum_range_succ]

/-- The sum of `|ψ(x, χ)|²` over the primitive characters mod `d`. -/
noncomputable def primSq (x : ℝ) (d : ℕ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ d with χ.IsPrimitive, ‖psiChar x χ‖ ^ 2

theorem primSq_nonneg (x : ℝ) (d : ℕ) : 0 ≤ primSq x d :=
  sum_nonneg fun _ _ ↦ by positivity

/-- The large sieve for characters applied to `Λ`:
`∑_{d ≤ r} (d/φ(d)) ∑*_{χ mod d} |ψ(x, χ)|² ≤ (4N + 5r² + 4) ∑_{n ≤ N} Λ(n)²`, `N = ⌊x⌋`. -/
theorem sum_primSq_le (x : ℝ) (r : ℕ) :
    ∑ d ∈ Icc 1 r, (d : ℝ) / d.totient * primSq x d ≤
      (4 * ⌊x⌋₊ + 5 * (r : ℝ) ^ 2 + 4) * ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [zero_lt_one, Icc_eq_empty_of_lt, sum_empty]
    positivity
  have h := largeSieve_characters hr 1 ⌊x⌋₊ (fun n ↦ (Λ (n + 1) : ℂ))
  have e1 : ∀ d, ∀ χ : DirichletCharacter ℂ d, psiChar x χ =
      ∑ n ∈ range ⌊x⌋₊, (Λ (n + 1) : ℂ) * χ (((1 : ℤ) + n : ℤ) : ZMod d) := by
    intro d χ
    rw [psiChar, sum_Ioc_zero_eq_sum_range]
    refine sum_congr rfl fun n _ ↦ ?_
    push_cast; ring_nf
  have e2 : ∑ n ∈ range ⌊x⌋₊, ‖(Λ (n + 1) : ℂ)‖ ^ 2 = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 := by
    rw [sum_Ioc_zero_eq_sum_range]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [e2] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun d _ ↦ ?_
  simp only [primSq, e1]

/-- `∑_{n ≤ x} Λ(n)² ≤ 7 x log x` for `x ≥ 1` (Chebyshev). -/
theorem sum_vonMangoldt_sq_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 ≤ 7 * x * Real.log x := by
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  calc ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n ^ 2 ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * Real.log x := by
        refine sum_le_sum fun n hn ↦ ?_
        rw [sq]
        refine mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
        refine vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
        · exact_mod_cast (mem_Ioc.1 hn).1
        · exact (Nat.cast_le.2 (mem_Ioc.1 hn).2).trans (Nat.floor_le (by linarith))
    _ = Chebyshev.psi x * Real.log x := by rw [← sum_mul]; rfl
    _ ≤ (7 * x) * Real.log x := by
        refine mul_le_mul_of_nonneg_right ?_ hL
        refine (Chebyshev.psi_le_const_mul_self (by linarith)).trans ?_
        have : Real.log 4 ≤ 3 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
        nlinarith
    _ = 7 * x * Real.log x := by ring

/-! ### Step 5: auxiliary estimates -/

/-- `∑_k 1/(k φ(k))` converges. -/
theorem exists_sum_inv_totient_div_le :
    ∃ K : ℝ, ∀ Q : ℕ, ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ / k ≤ K := by
  set f : ℕ → ℝ := fun k ↦ ((k.totient : ℝ))⁻¹ / k with hf
  set g : ℕ → ℝ := fun k ↦ 3 * (1 / (k : ℝ) ^ ((3 : ℝ) / 2)) with hg
  have hg_sum : Summable g :=
    (Real.summable_one_div_nat_rpow.2 (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 3
  have hf0 : ∀ k, 0 ≤ f k := fun k ↦ by positivity
  have hfg : ∀ k, f k ≤ g k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hf, hg]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hpow : (k : ℝ) ^ ((3 : ℝ) / 2) = k * √(k : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add hk0, Real.rpow_one]
    simp only [hf, hg]
    rw [hpow, div_eq_mul_inv, mul_one_div]
    calc ((k.totient : ℝ))⁻¹ * (k : ℝ)⁻¹ ≤ 3 / √(k : ℝ) * (k : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (inv_totient_le hk) (by positivity)
      _ = 3 / (k * √(k : ℝ)) := by field_simp
  have hf_sum : Summable f := Summable.of_nonneg_of_le hf0 hfg hg_sum
  exact ⟨∑' k, f k, fun Q ↦ hf_sum.sum_le_tsum _ fun k _ ↦ hf0 k⟩

/-- `y/2 ≤ max 1 ⌊y⌋` for `y ≥ 0`. -/
theorem half_le_max_one_floor {y : ℝ} : y / 2 ≤ ((max 1 ⌊y⌋₊ : ℕ) : ℝ) := by
  rcases lt_or_ge y 2 with h | h
  · calc y / 2 ≤ 1 := by linarith
      _ ≤ _ := by exact_mod_cast le_max_left 1 ⌊y⌋₊
  · calc y / 2 ≤ y - 1 := by linarith
      _ ≤ ⌊y⌋₊ := (Nat.sub_one_lt_floor y).le
      _ ≤ _ := by exact_mod_cast le_max_right 1 ⌊y⌋₊

/-- `(log x)³ ≤ 27 x` for `x ≥ 0`. -/
theorem log_cube_le {x : ℝ} (hx : 0 ≤ x) : Real.log x ^ 3 ≤ 27 * x := by
  rcases lt_or_ge x 1 with h | h
  · rcases eq_or_lt_of_le hx with rfl | hx0
    · simp
    have : Real.log x ≤ 0 := Real.log_nonpos hx h.le
    nlinarith [pow_two_nonneg (Real.log x)]
  have hL : 0 ≤ Real.log x := Real.log_nonneg h
  have h1 := Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1 / 3)
  have h2 : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have h3 : Real.log x ≤ 3 * x ^ ((1 : ℝ) / 3) := by
    rw [div_div_eq_mul_div, div_one] at h1; linarith
  calc Real.log x ^ 3 ≤ (3 * x ^ ((1 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ hL h3 3
    _ = 27 * x := by rw [mul_pow, h2]; norm_num

/-- Siegel–Walfisz for the small conductors: `(1/φ(d)) ∑*_{χ mod d} |ψ(x, χ)|² ≤ (C x/(log x)^B)²`. -/
theorem inv_totient_mul_primSq_le {B C : ℝ}
    (hSW : ∀ x : ℝ, 2 < x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖psiChar x χ‖ ≤ C * x / Real.log x ^ B)
    {x : ℝ} (hx : 2 < x) {d : ℕ} (hd : 2 ≤ d) (hdB : (d : ℝ) ≤ Real.log x ^ B) :
    ((d.totient : ℝ))⁻¹ * primSq x d ≤ (C * x / Real.log x ^ B) ^ 2 := by
  have : NeZero d := ⟨by omega⟩
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hbound : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (·.IsPrimitive),
      ‖psiChar x χ‖ ^ 2 ≤ (C * x / Real.log x ^ B) ^ 2 := by
    intro χ hχ
    have h := hSW x hx d (by omega) hdB χ (ne_one_of_isPrimitive hd (mem_filter.1 hχ).2)
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hcard : (((univ : Finset (DirichletCharacter ℂ d)).filter (·.IsPrimitive)).card : ℝ) ≤
      d.totient := by
    have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
    rw [Nat.card_eq_fintype_card] at h
    exact_mod_cast (card_filter_le _ _).trans (by rw [card_univ, h])
  have := sum_le_sum hbound
  rw [sum_const, nsmul_eq_mul] at this
  rw [inv_mul_eq_div, div_le_iff₀ hφ]
  calc primSq x d ≤ _ := this
    _ ≤ (d.totient : ℝ) * (C * x / Real.log x ^ B) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

/-! ### The theorem -/

/-- `∑_{n ≤ x, (n, q) > 1} Λ(n) ≤ 3 (log x)²` for `1 ≤ q ≤ x`, `x > 2`. -/
theorem sum_vonMangoldt_not_coprime_le_sq {x : ℝ} (hx : 2 < x) {q : ℕ} (hq : 1 ≤ q)
    (hqx : (q : ℝ) ≤ x) :
    ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n ≤ 3 * Real.log x ^ 2 := by
  have hp : q.primeFactors.card ≤ Nat.log 2 q := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    calc 2 ^ #q.primeFactors ≤ ∏ p ∈ q.primeFactors, p :=
          pow_card_le_prod _ _ _ fun p h ↦ (Nat.prime_of_mem_primeFactors h).two_le
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hd : (q.primeFactors.card : ℝ) ≤ 3 * Real.log x :=
    le_trans (Nat.cast_le.mpr (hp.trans (Nat.le_succ _))) (natLog_add_one_le hx hqx)
  have hf : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hlog : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast hf) (Nat.floor_le (by linarith))
  refine (sum_vonMangoldt_not_coprime_le_card (by omega) ⌊x⌋₊).trans ?_
  calc (q.primeFactors.card : ℝ) * Real.log (⌊x⌋₊ : ℝ) ≤ (3 * Real.log x) * Real.log x :=
        mul_le_mul hd hlog (Real.log_natCast_nonneg _) ((Nat.cast_nonneg _).trans hd)
    _ = 3 * Real.log x ^ 2 := by ring

/-- Steps 1 and 2: `V(x, Q) ≤ 2 ∑_{k ≤ Q} (1/φ(k)) ∑_{2 ≤ d ≤ Q/k} P(d)/φ(d) + 18 Q (log x)⁴`,
with `P(d) = ∑*_{χ mod d} |ψ(x, χ)|²`. -/
theorem varianceBDH_le_primSq {x : ℝ} (hx : 2 < x) {Q : ℕ} (hQ : (Q : ℝ) ≤ x) :
    varianceBDH x Q ≤
      2 * ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ *
          ∑ d ∈ Icc 2 (Q / k), ((d.totient : ℝ))⁻¹ * primSq x d +
        18 * Real.log x ^ 4 * Q := by
  have hq : ∀ q ∈ Icc 1 Q, ∑ a ∈ range q with Nat.Coprime a q,
      (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2 ≤
      2 * (((q.totient : ℝ))⁻¹ * ∑ d ∈ q.divisors with 2 ≤ d, primSq x d) +
        18 * Real.log x ^ 4 := by
    intro q hq
    have hq' := mem_Icc.1 hq
    have : NeZero q := ⟨by omega⟩
    refine (sum_units_sq_le x).trans ?_
    have hG := sum_ne_one_le_sum_divisors (q := q) (fun s : CharPair ↦ ‖psiChar x s.2‖ ^ 2)
      fun _ ↦ by positivity
    have hT := sum_vonMangoldt_not_coprime_le_sq hx hq'.1
      ((Nat.cast_le.2 hq'.2).trans hQ)
    have hT0 : 0 ≤ ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n :=
      sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
    refine add_le_add ?_ ?_
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
      exact hG
    · have := pow_le_pow_left₀ hT0 hT 2
      nlinarith
  refine (sum_le_sum hq).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (sum_divisors_weight_le' Q _ (primSq_nonneg x)) (by norm_num)) (le_of_eq ?_)
  simp; ring

/-- **The Barban–Davenport–Halberstam theorem.** For every `A > 0` there is `C` with
`∑_{q ≤ Q} ∑_{(a, q) = 1} (ψ(x; q, a) − ψ(x)/φ(q))² ≤ C (x Q log x + x² / (log x)^A)`
for all `x > 2` and `Q ≤ x`. -/
theorem barbanDavenportHalberstam : BarbanDavenportHalberstamStatement := by
  intro A hA
  set B : ℝ := A + 3 with hB
  obtain ⟨C₀, hC₀, hSW⟩ := siegelWalfiszChar_of_siegel siegel B (by linarith)
  obtain ⟨K, hK⟩ := exists_sum_inv_totient_div_le
  have hK0 : 0 ≤ K := le_trans (by simp) (hK 0)
  refine ⟨24 * C₀ ^ 2 + 2688 + 140 * K + 486 + 1, by positivity, fun x hx Q hQ ↦ ?_⟩
  set L := Real.log x with hLdef
  set N := ⌊x⌋₊ with hN
  set Λ2 := ∑ n ∈ Ioc 0 N, Λ n ^ 2 with hΛ2
  have hx0 : 0 < x := by linarith
  have hL23 : 2 / 3 ≤ L := two_thirds_le_log_two.trans (Real.log_le_log (by norm_num) hx.le)
  have hL0 : 0 < L := by linarith
  have hΛ2le : Λ2 ≤ 7 * x * L := sum_vonMangoldt_sq_le (by linarith)
  have hΛ20 : 0 ≤ Λ2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hLB : L ^ B = L ^ A * L ^ 3 := by
    rw [hB, Real.rpow_add hL0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  have hLBpos : 0 < L ^ B := Real.rpow_pos_of_pos hL0 B
  set Q₁ : ℕ := max 1 ⌊L ^ B⌋₊ with hQ₁
  have hQ₁1 : 1 ≤ Q₁ := le_max_left _ _
  have hQ₁B : L ^ B / 2 ≤ (Q₁ : ℝ) := half_le_max_one_floor
  set α : ℝ := (4 * N + 4) * Λ2 with hα
  set β : ℝ := 5 * Λ2 with hβ
  set M : ℝ := (C₀ * x / L ^ B) ^ 2 with hM
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  -- the bound for each cofactor `k`
  have hk : ∀ k ∈ Icc 1 Q, ∑ d ∈ Icc 2 (Q / k), ((d.totient : ℝ))⁻¹ * primSq x d ≤
      L ^ B * M + 2 * α / Q₁ + 2 * β * ((Q / k : ℕ) : ℝ) := by
    intro k _
    set f : ℕ → ℝ := fun d ↦ ((d.totient : ℝ))⁻¹ * primSq x d with hf
    have hf0 : ∀ d, 0 ≤ f d := fun d ↦ mul_nonneg (by positivity) (primSq_nonneg x d)
    have hsplit : ∑ d ∈ Icc 2 (Q / k), f d ≤ ∑ d ∈ Icc 2 Q₁, f d + ∑ d ∈ Ioc Q₁ (Q / k), f d := by
      rw [← sum_union (disjoint_left.2 fun d h1 h2 ↦ by
        simp only [mem_Icc, mem_Ioc] at h1 h2; omega)]
      refine sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) fun d _ _ ↦ hf0 d
      simp only [mem_union, mem_Icc, mem_Ioc] at hd ⊢
      omega
    have hsmall : ∑ d ∈ Icc 2 Q₁, f d ≤ L ^ B * M := by
      rcases le_or_gt Q₁ 1 with h1 | h2
      · rw [Icc_eq_empty (by omega), sum_empty]; positivity
      have hQ₁eq : Q₁ = ⌊L ^ B⌋₊ := by
        rw [hQ₁] at h2 ⊢; exact max_eq_right (by omega)
      have hQ₁le : (Q₁ : ℝ) ≤ L ^ B := by rw [hQ₁eq]; exact Nat.floor_le hLBpos.le
      have hle : ∀ d ∈ Icc 2 Q₁, f d ≤ M := by
        intro d hd
        have hd' := mem_Icc.1 hd
        exact inv_totient_mul_primSq_le hSW hx hd'.1
          ((Nat.cast_le.2 hd'.2).trans hQ₁le)
      refine (sum_le_sum hle).trans ?_
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc ((Q₁ + 1 - 2 : ℕ) : ℝ) ≤ Q₁ := by exact_mod_cast (by omega : Q₁ + 1 - 2 ≤ Q₁)
        _ ≤ L ^ B := hQ₁le
    have hlarge : ∑ d ∈ Ioc Q₁ (Q / k), f d ≤ 2 * α / Q₁ + 2 * β * ((Q / k : ℕ) : ℝ) := by
      have e : ∀ d ∈ Ioc Q₁ (Q / k), f d = ((d : ℝ) / d.totient * primSq x d) / d := by
        intro d hd
        have hd0 : (0 : ℝ) < d := by
          have := (mem_Ioc.1 hd).1; exact_mod_cast (by omega : 0 < d)
        simp only [hf]; field_simp
      rw [sum_congr rfl e]
      refine sum_Ioc_div_le (fun d ↦ (d : ℝ) / d.totient * primSq x d)
        (fun d ↦ mul_nonneg (by positivity) (primSq_nonneg x d)) hα0 hβ0 (fun r ↦ ?_) hQ₁1 _
      refine (sum_primSq_le x r).trans (le_of_eq ?_)
      simp only [hα, hβ, hN, hΛ2]; ring
    linarith
  -- summing over `k`
  have hS := sum_inv_totient_le_sq hx hQ
  have hsum : ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ *
        ∑ d ∈ Icc 2 (Q / k), ((d.totient : ℝ))⁻¹ * primSq x d ≤
      8 * L ^ 2 * (L ^ B * M + 2 * α / Q₁) + 2 * β * Q * K := by
    calc _ ≤ ∑ k ∈ Icc 1 Q, (((k.totient : ℝ))⁻¹ * (L ^ B * M + 2 * α / Q₁) +
          2 * β * Q * (((k.totient : ℝ))⁻¹ / k)) := by
          refine sum_le_sum fun k hk' ↦ ?_
          have hk1 : (0 : ℝ) < k := by exact_mod_cast (mem_Icc.1 hk').1
          refine (mul_le_mul_of_nonneg_left (hk k hk') (by positivity)).trans ?_
          have hdiv : ((Q / k : ℕ) : ℝ) ≤ (Q : ℝ) / k := Nat.cast_div_le
          have : ((k.totient : ℝ))⁻¹ * (2 * β * ((Q / k : ℕ) : ℝ)) ≤
              2 * β * Q * (((k.totient : ℝ))⁻¹ / k) := by
            calc ((k.totient : ℝ))⁻¹ * (2 * β * ((Q / k : ℕ) : ℝ))
                ≤ ((k.totient : ℝ))⁻¹ * (2 * β * ((Q : ℝ) / k)) := by gcongr
              _ = _ := by ring
          rw [mul_add]; linarith
      _ = (∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹) * (L ^ B * M + 2 * α / Q₁) +
          2 * β * Q * ∑ k ∈ Icc 1 Q, ((k.totient : ℝ))⁻¹ / k := by
          rw [sum_add_distrib, ← sum_mul, ← mul_sum]
      _ ≤ 8 * L ^ 2 * (L ^ B * M + 2 * α / Q₁) + 2 * β * Q * K := by
          gcongr
          exact hK Q
  have hV := varianceBDH_le_primSq hx hQ
  -- the numerics
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have n1 : 8 * L ^ 2 * (L ^ B * M) ≤ 12 * C₀ ^ 2 * (x ^ 2 / L ^ A) := by
    have e : 8 * L ^ 2 * (L ^ B * M) = 8 * C₀ ^ 2 * (x ^ 2 / L ^ A) * (1 / L) := by
      rw [hM, hLB]; field_simp
    rw [e]
    have : 1 / L ≤ 3 / 2 := by rw [div_le_iff₀ hL0]; linarith
    have h0 : 0 ≤ 8 * C₀ ^ 2 * (x ^ 2 / L ^ A) := by positivity
    nlinarith
  have n2 : 8 * L ^ 2 * (2 * α / Q₁) ≤ 1344 * (x ^ 2 / L ^ A) := by
    have hα' : α ≤ 42 * x ^ 2 * L := by
      have : 4 * (N : ℝ) + 4 ≤ 6 * x := by linarith
      calc α ≤ (6 * x) * (7 * x * L) := by
            simp only [hα]; exact mul_le_mul this hΛ2le hΛ20 (by positivity)
        _ = 42 * x ^ 2 * L := by ring
    have hQ₁0 : (0 : ℝ) < Q₁ := by exact_mod_cast hQ₁1
    have hinv : 1 / (Q₁ : ℝ) ≤ 2 / L ^ B := by
      rw [div_le_div_iff₀ hQ₁0 hLBpos]; linarith
    calc 8 * L ^ 2 * (2 * α / Q₁) = 16 * L ^ 2 * α * (1 / Q₁) := by ring
      _ ≤ 16 * L ^ 2 * (42 * x ^ 2 * L) * (2 / L ^ B) := by gcongr
      _ = 1344 * (x ^ 2 / L ^ A) := by rw [hLB]; field_simp; ring
  have n3 : 2 * (2 * β * Q * K) ≤ 140 * K * (x * Q * L) := by
    have : β ≤ 35 * x * L := by simp only [hβ]; linarith
    calc 2 * (2 * β * Q * K) = 4 * β * (Q * K) := by ring
      _ ≤ 4 * (35 * x * L) * (Q * K) := by gcongr
      _ = 140 * K * (x * Q * L) := by ring
  have n4 : 18 * L ^ 4 * Q ≤ 486 * (x * Q * L) := by
    have h3 := log_cube_le hx0.le
    rw [← hLdef] at h3
    calc 18 * L ^ 4 * Q = 18 * (L ^ 3) * (L * Q) := by ring
      _ ≤ 18 * (27 * x) * (L * Q) := by gcongr
      _ = 486 * (x * Q * L) := by ring
  have hxQL : 0 ≤ x * Q * L := by positivity
  have hxA : 0 ≤ x ^ 2 / L ^ A := by positivity
  have hC0 : 0 ≤ C₀ ^ 2 * (x ^ 2 / L ^ A) := by positivity
  nlinarith [mul_nonneg hK0 hxQL]

/-- **Barban–Davenport–Halberstam** in the range `x/(log x)^A ≤ Q ≤ x`:
`∑_{q ≤ Q} ∑_{(a, q) = 1} (ψ(x; q, a) − ψ(x)/φ(q))² ≤ C x Q log x`. -/
theorem barbanDavenportHalberstam_range {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ Q : ℕ, x / Real.log x ^ A ≤ Q → (Q : ℝ) ≤ x →
      varianceBDH x Q ≤ C * (x * Q * Real.log x) := by
  obtain ⟨C, hC, h⟩ := barbanDavenportHalberstam A hA
  refine ⟨3 * C, by positivity, fun x hx Q hQ1 hQ2 ↦ (h x hx Q hQ2).trans ?_⟩
  have hL : 2 / 3 ≤ Real.log x :=
    two_thirds_le_log_two.trans (Real.log_le_log (by norm_num) hx.le)
  have hx0 : 0 < x := by linarith
  have h1 : x ^ 2 / Real.log x ^ A ≤ x * Q := by
    rw [sq, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hQ1 hx0.le
  have h2 : x * Q ≤ (3 / 2) * (x * Q * Real.log x) := by
    have : 0 ≤ x * Q := by positivity
    nlinarith
  have : 0 ≤ x * Q * Real.log x := by positivity
  nlinarith

end ElliottHalberstam
