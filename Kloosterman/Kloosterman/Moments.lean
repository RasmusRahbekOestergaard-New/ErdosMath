/-
Moments of Kloosterman sums and Kloosterman's bound.
-/
import Kloosterman.Basic

/-!
# Moments of Kloosterman sums and Kloosterman's bound

* `sum_norm_sq_addChar`: Parseval in two variables. For points `(u_s, w_s)` in `(ℤ/q)²`,
  `∑_{a, b mod q} |∑_s e((a u_s + b w_s)/q)|² = q² · #{(s, t) : u_s = u_t, w_s = w_t}`.
* `sum_norm_sq_kloosterman`: the second moment `∑_{a, b} |K(a, b; q)|² = q² φ(q)`.
* `sum_norm_pow_four_kloosterman`: the fourth moment
  `∑_{a, b} |K(a, b; q)|⁴ = q² · N(q)`, where `N(q)` (`fourCount`) counts the units
  `x₁, x₂, y₁, y₂` mod `q` with `x₁ + x₂ = y₁ + y₂` and `x₁⁻¹ + x₂⁻¹ = y₁⁻¹ + y₂⁻¹`.
* `totient_mul_norm_pow_four_le`: `φ(q) |K(a, b; q)|⁴ ≤ q² N(q)` when `a` is a unit.
* `fourCount_le`: `N(p) ≤ 3 (p − 1)²` for a prime `p`.
* `norm_kloosterman_pow_four_le`, `norm_kloosterman_le_rpow`: **Kloosterman's bound**. For a
  prime `p` and `(a, b) ≠ (0, 0)`, `|K(a, b; p)|⁴ ≤ 3 p³`, hence `|K(a, b; p)| ≤ 2 p^{3/4}`.

All of this is classical (Kloosterman 1926). Weil's bound `|K(a, b; p)| ≤ 2 √p` is not proved
here.
-/

open Finset

namespace Kloosterman

variable {q : ℕ} [NeZero q]

/-- **Parseval in two variables.** For points `(u s, w s)` of `(ℤ/q)²`,
`∑_{a, b} |∑_s e((a u_s + b w_s)/q)|² = q² · #{(s, t) : u_s = u_t and w_s = w_t}`. -/
theorem sum_norm_sq_addChar {ι : Type*} [Fintype ι] (u w : ι → ZMod q) :
    ∑ ab : ZMod q × ZMod q, ‖∑ s, ZMod.stdAddChar (ab.1 * u s + ab.2 * w s)‖ ^ 2 =
      (q : ℝ) ^ 2 * (univ.filter fun st : ι × ι ↦ u st.1 = u st.2 ∧ w st.1 = w st.2).card := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, conj_stdAddChar, sum_mul_sum, ← Fintype.sum_prod_type']
  rw [Fintype.sum_prod_type_right]
  dsimp only
  have key : ∀ st : ι × ι, ∑ ab : ZMod q × ZMod q,
      ZMod.stdAddChar (ab.1 * u st.1 + ab.2 * w st.1) *
        ZMod.stdAddChar (-(ab.1 * u st.2 + ab.2 * w st.2)) =
      if u st.1 = u st.2 ∧ w st.1 = w st.2 then (q : ℂ) ^ 2 else 0 := by
    intro st
    have e : ∀ ab : ZMod q × ZMod q,
        ZMod.stdAddChar (ab.1 * u st.1 + ab.2 * w st.1) *
          ZMod.stdAddChar (-(ab.1 * u st.2 + ab.2 * w st.2)) =
        ZMod.stdAddChar (ab.1 * (u st.1 - u st.2)) *
          ZMod.stdAddChar (ab.2 * (w st.1 - w st.2)) := by
      intro ab
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [e]
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, ← sum_mul, sum_stdAddChar_mul, sub_eq_zero]
    by_cases h1 : u st.1 = u st.2 <;> by_cases h2 : w st.1 = w st.2 <;> simp [h1, h2, sq]
  simp_rw [key]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- The second moment: `∑_{a, b mod q} |K(a, b; q)|² = q² φ(q)`. -/
theorem sum_norm_sq_kloosterman :
    ∑ ab : ZMod q × ZMod q, ‖kloosterman ab.1 ab.2‖ ^ 2 = (q : ℝ) ^ 2 * q.totient := by
  have h := sum_norm_sq_addChar (q := q) (fun x : (ZMod q)ˣ ↦ (x : ZMod q))
    (fun x : (ZMod q)ˣ ↦ ((x⁻¹ : (ZMod q)ˣ) : ZMod q))
  have hc : (univ.filter fun st : (ZMod q)ˣ × (ZMod q)ˣ ↦ (st.1 : ZMod q) = st.2 ∧
      ((st.1⁻¹ : (ZMod q)ˣ) : ZMod q) = ((st.2⁻¹ : (ZMod q)ˣ) : ZMod q)).card = q.totient := by
    rw [← ZMod.card_units_eq_totient q, ← Finset.card_univ]
    refine (Finset.card_bij (fun x _ ↦ (x, x)) (fun x _ ↦ by simp) (fun _ _ _ _ h ↦ by simpa using h)
      fun st hst ↦ ⟨st.1, mem_univ _, ?_⟩).symm
    have := Units.ext (mem_filter.1 hst).2.1
    exact Prod.ext rfl this
  rw [hc] at h
  exact h

/-- `N(q)`: the number of units `x₁, x₂, y₁, y₂` mod `q` with `x₁ + x₂ = y₁ + y₂` and
`x₁⁻¹ + x₂⁻¹ = y₁⁻¹ + y₂⁻¹`. -/
noncomputable def fourCount (q : ℕ) [NeZero q] : ℕ :=
  (univ.filter fun st : ((ZMod q)ˣ × (ZMod q)ˣ) × ((ZMod q)ˣ × (ZMod q)ˣ) ↦
    (st.1.1 : ZMod q) + (st.1.2 : ZMod q) = (st.2.1 : ZMod q) + (st.2.2 : ZMod q) ∧
    ((st.1.1⁻¹ : (ZMod q)ˣ) : ZMod q) + ((st.1.2⁻¹ : (ZMod q)ˣ) : ZMod q) =
      ((st.2.1⁻¹ : (ZMod q)ˣ) : ZMod q) + ((st.2.2⁻¹ : (ZMod q)ˣ) : ZMod q)).card

/-- `K(a, b)² = ∑_{x, y} e((a (x + y) + b (x⁻¹ + y⁻¹))/q)`. -/
theorem kloosterman_sq (a b : ZMod q) :
    kloosterman a b ^ 2 = ∑ s : (ZMod q)ˣ × (ZMod q)ˣ,
      ZMod.stdAddChar (a * ((s.1 : ZMod q) + (s.2 : ZMod q)) +
        b * (((s.1⁻¹ : (ZMod q)ˣ) : ZMod q) + ((s.2⁻¹ : (ZMod q)ˣ) : ZMod q))) := by
  rw [sq, kloosterman, sum_mul_sum, ← Fintype.sum_prod_type']
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- The fourth moment: `∑_{a, b mod q} |K(a, b; q)|⁴ = q² N(q)`. -/
theorem sum_norm_pow_four_kloosterman :
    ∑ ab : ZMod q × ZMod q, ‖kloosterman ab.1 ab.2‖ ^ 4 = (q : ℝ) ^ 2 * fourCount q := by
  have h := sum_norm_sq_addChar (q := q)
    (fun s : (ZMod q)ˣ × (ZMod q)ˣ ↦ (s.1 : ZMod q) + (s.2 : ZMod q))
    (fun s : (ZMod q)ˣ × (ZMod q)ˣ ↦
      ((s.1⁻¹ : (ZMod q)ˣ) : ZMod q) + ((s.2⁻¹ : (ZMod q)ˣ) : ZMod q))
  rw [fourCount, ← h]
  refine sum_congr rfl fun ab _ ↦ ?_
  rw [← kloosterman_sq, norm_pow, ← pow_mul]

/-- If `a` is a unit then `φ(q) |K(a, b; q)|⁴ ≤ q² N(q)`: the `φ(q)` pairs `(a u, b u⁻¹)` all
have the same Kloosterman sum. -/
theorem totient_mul_norm_pow_four_le (a : (ZMod q)ˣ) (b : ZMod q) :
    (q.totient : ℝ) * ‖kloosterman (a : ZMod q) b‖ ^ 4 ≤ (q : ℝ) ^ 2 * fourCount q := by
  classical
  rw [← sum_norm_pow_four_kloosterman]
  set f : (ZMod q)ˣ → ZMod q × ZMod q :=
    fun u ↦ ((a : ZMod q) * u, b * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) with hf
  have hinj : Function.Injective f := by
    intro u v huv
    have h1 : ((a * u : (ZMod q)ˣ) : ZMod q) = ((a * v : (ZMod q)ˣ) : ZMod q) := by
      simpa [hf] using congrArg Prod.fst huv
    exact mul_left_cancel (Units.ext h1)
  calc (q.totient : ℝ) * ‖kloosterman (a : ZMod q) b‖ ^ 4
      = ∑ u : (ZMod q)ˣ, ‖kloosterman (f u).1 (f u).2‖ ^ 4 := by
        simp only [hf, kloosterman_mul_unit_inv, sum_const, card_univ,
          ZMod.card_units_eq_totient, nsmul_eq_mul]
    _ = ∑ ab ∈ univ.image f, ‖kloosterman ab.1 ab.2‖ ^ 4 := by
        rw [sum_image fun u _ v _ h ↦ hinj h]
    _ ≤ ∑ ab : ZMod q × ZMod q, ‖kloosterman ab.1 ab.2‖ ^ 4 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity

section prime

variable {p : ℕ} [Fact p.Prime]

/-- For a prime `p`, the solutions counted by `N(p)` have `{y₁, y₂} = {x₁, x₂}` or
`x₁ + x₂ = y₁ + y₂ = 0`, so `N(p) ≤ 3 (p − 1)²`. -/
theorem fourCount_le : fourCount p ≤ 3 * (p - 1) ^ 2 := by
  classical
  set U := (ZMod p)ˣ
  have hU : Fintype.card (U × U) = (p - 1) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out, sq]
  set g₁ : U × U → (U × U) × (U × U) := fun s ↦ (s, s)
  set g₂ : U × U → (U × U) × (U × U) := fun s ↦ (s, (s.2, s.1))
  set g₃ : U × U → (U × U) × (U × U) := fun s ↦ ((s.1, -s.1), (s.2, -s.2))
  have hsub : (univ.filter fun st : (U × U) × (U × U) ↦
      (st.1.1 : ZMod p) + (st.1.2 : ZMod p) = (st.2.1 : ZMod p) + (st.2.2 : ZMod p) ∧
      ((st.1.1⁻¹ : U) : ZMod p) + ((st.1.2⁻¹ : U) : ZMod p) =
        ((st.2.1⁻¹ : U) : ZMod p) + ((st.2.2⁻¹ : U) : ZMod p)) ⊆
      univ.image g₁ ∪ univ.image g₂ ∪ univ.image g₃ := by
    rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ hst
    obtain ⟨h1, h2⟩ := (mem_filter.1 hst).2
    simp only at h1 h2
    have e1 : ((x₁⁻¹ : U) : ZMod p) * x₁ = 1 := x₁.inv_mul
    have e2 : ((x₂⁻¹ : U) : ZMod p) * x₂ = 1 := x₂.inv_mul
    have f1 : ((y₁⁻¹ : U) : ZMod p) * y₁ = 1 := y₁.inv_mul
    have f2 : ((y₂⁻¹ : U) : ZMod p) * y₂ = 1 := y₂.inv_mul
    have G : ((x₁ : ZMod p) + x₂) * ((y₁ : ZMod p) * y₂) =
        ((y₁ : ZMod p) + y₂) * ((x₁ : ZMod p) * x₂) := by
      linear_combination ((x₁ : ZMod p) * x₂ * y₁ * y₂) * h2 - ((x₂ : ZMod p) * y₁ * y₂) * e1 -
        ((x₁ : ZMod p) * y₁ * y₂) * e2 + ((y₂ : ZMod p) * x₁ * x₂) * f1 +
        ((y₁ : ZMod p) * x₁ * x₂) * f2
    have G' : ((x₁ : ZMod p) + x₂) * ((y₁ : ZMod p) * y₂ - (x₁ : ZMod p) * x₂) = 0 := by
      linear_combination G - ((x₁ : ZMod p) * x₂) * h1
    simp only [mem_union, mem_image, mem_univ, true_and]
    rcases mul_eq_zero.1 G' with h0 | hP
    · -- `x₁ + x₂ = 0`
      right
      refine ⟨(x₁, y₁), ?_⟩
      have hx : x₂ = -x₁ := Units.ext (by
        rw [Units.val_neg]; linear_combination h0)
      have hy : y₂ = -y₁ := Units.ext (by
        rw [Units.val_neg]; linear_combination h0 - h1)
      simp [g₃, hx, hy]
    · -- `x₁ x₂ = y₁ y₂`
      have hprod : ((y₁ : ZMod p) - x₁) * ((y₁ : ZMod p) - x₂) = 0 := by
        linear_combination (-(y₁ : ZMod p)) * h1 - hP
      rcases mul_eq_zero.1 hprod with ha | hb
      · left; left
        refine ⟨(x₁, x₂), ?_⟩
        have hy1 : y₁ = x₁ := Units.ext (by linear_combination ha)
        have hy2 : y₂ = x₂ := Units.ext (by linear_combination -h1 - ha)
        simp [g₁, hy1, hy2]
      · left; right
        refine ⟨(x₁, x₂), ?_⟩
        have hy1 : y₁ = x₂ := Units.ext (by linear_combination hb)
        have hy2 : y₂ = x₁ := Units.ext (by linear_combination -h1 - hb)
        simp [g₂, hy1, hy2]
  calc fourCount p ≤ (univ.image g₁ ∪ univ.image g₂ ∪ univ.image g₃).card := card_le_card hsub
    _ ≤ (univ.image g₁).card + (univ.image g₂).card + (univ.image g₃).card :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ (p - 1) ^ 2 + (p - 1) ^ 2 + (p - 1) ^ 2 := by
        refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_ <;>
          exact card_image_le.trans (by rw [card_univ, hU])
    _ = 3 * (p - 1) ^ 2 := by ring

/-- **Kloosterman's bound**, fourth-power form, for a unit `a`: `|K(a, b; p)|⁴ ≤ 3 p³`. -/
theorem norm_kloosterman_pow_four_le_of_unit (a : (ZMod p)ˣ) (b : ZMod p) :
    ‖kloosterman (a : ZMod p) b‖ ^ 4 ≤ 3 * (p : ℝ) ^ 3 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h := totient_mul_norm_pow_four_le a b
  rw [Nat.totient_prime Fact.out] at h
  have hN : (fourCount p : ℝ) ≤ 3 * ((p - 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast fourCount_le (p := p)
  have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hle : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  have hsq : ((p - 1 : ℕ) : ℝ) ^ 2 ≤ ((p - 1 : ℕ) : ℝ) * p := by nlinarith
  have h2 : ((p - 1 : ℕ) : ℝ) * ‖kloosterman (a : ZMod p) b‖ ^ 4 ≤
      ((p - 1 : ℕ) : ℝ) * (3 * (p : ℝ) ^ 3) := by
    calc _ ≤ (p : ℝ) ^ 2 * fourCount p := h
      _ ≤ (p : ℝ) ^ 2 * (3 * ((p - 1 : ℕ) : ℝ) ^ 2) := by gcongr
      _ ≤ (p : ℝ) ^ 2 * (3 * (((p - 1 : ℕ) : ℝ) * p)) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h2 hp1

/-- **Kloosterman's bound**, fourth-power form: for a prime `p` and `(a, b) ≠ (0, 0)`,
`|K(a, b; p)|⁴ ≤ 3 p³`. -/
theorem norm_kloosterman_pow_four_le {a b : ZMod p} (h : a ≠ 0 ∨ b ≠ 0) :
    ‖kloosterman a b‖ ^ 4 ≤ 3 * (p : ℝ) ^ 3 := by
  rcases h with ha | hb
  · exact norm_kloosterman_pow_four_le_of_unit (Units.mk0 a ha) b
  · rw [kloosterman_comm]
    exact norm_kloosterman_pow_four_le_of_unit (Units.mk0 b hb) a

/-- **Kloosterman's bound**: for a prime `p` and `(a, b) ≠ (0, 0)`,
`|K(a, b; p)| ≤ 2 p^{3/4}`. -/
theorem norm_kloosterman_le_rpow {a b : ZMod p} (h : a ≠ 0 ∨ b ≠ 0) :
    ‖kloosterman a b‖ ≤ 2 * (p : ℝ) ^ (3 / 4 : ℝ) := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h4 := norm_kloosterman_pow_four_le h
  have e : (2 * (p : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = 16 * (p : ℝ) ^ 3 := by
    rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hp0]
    norm_num
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [e]
  have : (0 : ℝ) ≤ (p : ℝ) ^ 3 := by positivity
  linarith

end prime

end Kloosterman
