/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Young.Hybrid.MainKey
import Young.Hybrid.SInftyReduce

/-!
# Generic reduction of a pair sum to bilinear forms (blueprint, Section 5.5)

For any weight `R(g; m₁, m₂)`, the pair sum `Σ_{x,y} α_x \bar α_y R(g, m₁, m₂)` at the true gcds
`g = (x₁, y₁)(x₂, y₂)` is the Möbius combination over `(g₁, g₂, e₁, e₂)` of the bilinear forms
`Σ_{u,v ∈ pairs(N/(g₁g₂))} A_u \bar A_v R(g₁g₂, u₁v₂, v₁u₂)`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid

open scoped Classical in
theorem sum_pairs_reduced (N : ℝ) (α : ℕ × ℕ → ℂ) (R : ℕ → ℕ → ℕ → ℂ) :
    ∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
        R (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
          (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) =
      ∑ g₁ ∈ Icc 1 ⌊N⌋₊, ∑ g₂ ∈ Icc 1 ⌊N⌋₊, ∑ e₁ ∈ Icc 1 ⌊N⌋₊, ∑ e₂ ∈ Icc 1 ⌊N⌋₊,
        (μ e₁ : ℂ) * (μ e₂ : ℂ) * ∑ u ∈ pairs (N / (g₁ * g₂)), ∑ v ∈ pairs (N / (g₁ * g₂)),
          redCoeff N α g₁ g₂ e₁ e₂ u * conj (redCoeff N α g₁ g₂ e₁ e₂ v) *
            R (g₁ * g₂) (u.1 * v.2) (v.1 * u.2) := by
  set f : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ → ℂ := fun g₁ g₂ x y ↦
    α x * conj (α y) * R (g₁ * g₂) (mOne g₁ g₂ x y) (mTwo g₁ g₂ x y) with hf
  rw [show (∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
        R (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2) (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
          (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)) =
      ∑ x ∈ pairs N, ∑ y ∈ pairs N, f (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y from rfl,
    sum_pairs_gcd_eq N f]
  refine sum_congr rfl fun g₁ hg₁ ↦ sum_congr rfl fun g₂ hg₂ ↦ sum_congr rfl fun e₁ _ ↦
    sum_congr rfl fun e₂ _ ↦ ?_
  congr 1
  have hg₁0 : g₁ ≠ 0 := by have := (mem_Icc.1 hg₁).1; omega
  have hg₂0 : g₂ ≠ 0 := by have := (mem_Icc.1 hg₂).1; omega
  have hy : ∀ x ∈ pairs N, (∑ y ∈ pairs N,
      if g₁ * e₁ ∣ x.1 ∧ g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ x.2 ∧ g₂ * e₂ ∣ y.2 then
        f g₁ g₂ x y else 0) =
      if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then
        ∑ v ∈ pairs (N / (g₁ * g₂)), (if e₁ ∣ v.1 ∧ e₂ ∣ v.2 ∧ liftPair g₁ g₂ v ∈ pairs N then
          f g₁ g₂ x (liftPair g₁ g₂ v) else 0)
      else 0 := by
    intro x _
    split_ifs with hx
    · rw [← sum_pairs_div_eq (e₁ := e₁) (e₂ := e₂) hg₁0 hg₂0 (fun y ↦ f g₁ g₂ x y)]
      refine sum_congr rfl fun y _ ↦ ?_
      by_cases hy' : g₁ * e₁ ∣ y.1 ∧ g₂ * e₂ ∣ y.2
      · rw [if_pos ⟨hx.1, hy'.1, hx.2, hy'.2⟩, if_pos hy']
      · rw [if_neg (fun h ↦ hy' ⟨h.2.1, h.2.2.2⟩), if_neg hy']
    · exact sum_eq_zero fun y _ ↦ if_neg fun h ↦ hx ⟨h.1, h.2.2.1⟩
  rw [sum_congr rfl hy, sum_pairs_div_eq (e₁ := e₁) (e₂ := e₂) hg₁0 hg₂0
    (fun x ↦ ∑ v ∈ pairs (N / (g₁ * g₂)), (if e₁ ∣ v.1 ∧ e₂ ∣ v.2 ∧ liftPair g₁ g₂ v ∈ pairs N then
          f g₁ g₂ x (liftPair g₁ g₂ v) else 0))]
  refine sum_congr rfl fun u _ ↦ ?_
  unfold redCoeff
  split_ifs with hu
  · refine sum_congr rfl fun v _ ↦ ?_
    split_ifs with hv
    · rw [hf]
      simp only
      rw [mOne_liftPair hg₁0 hg₂0, mTwo_liftPair hg₁0 hg₂0]
    · simp
  · simp

theorem indC_comm (m₁ m₂ ℓ : ℕ) : indC m₁ m₂ ℓ = indC m₂ m₁ ℓ := by
  unfold indC
  have : Nat.Coprime m₂ ℓ ∧ (m₁ : ZMod ℓ) = m₂ ↔ Nat.Coprime m₁ ℓ ∧ (m₂ : ZMod ℓ) = m₁ := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2.symm⟩
      rw [← ZMod.isUnit_iff_coprime, h2, ZMod.isUnit_iff_coprime]; exact h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2.symm⟩
      rw [← ZMod.isUnit_iff_coprime, h2, ZMod.isUnit_iff_coprime]; exact h1
  rw [if_congr this rfl rfl]

theorem conj_indC (m₁ m₂ ℓ : ℕ) : conj (indC m₁ m₂ ℓ) = indC m₁ m₂ ℓ := by
  unfold indC; split_ifs <;> simp

theorem wGen_add (B k g m₁ m₂ : ℕ) (h h' : ℕ → ℕ → ℕ → ℂ) :
    wGen B k g m₁ m₂ h + wGen B k g m₁ m₂ h' = wGen B k g m₁ m₂ (fun d r c ↦ h d r c + h' d r c) := by
  unfold wGen
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> ring

theorem wGen_congr {B k g m₁ m₂ : ℕ} {h h' : ℕ → ℕ → ℕ → ℂ} (hh : ∀ d r c, h d r c = h' d r c) :
    wGen B k g m₁ m₂ h = wGen B k g m₁ m₂ h' := by
  have : h = h' := funext fun d ↦ funext fun r ↦ funext fun c ↦ hh d r c
  rw [this]

open scoped Classical in
theorem wGen_swap (B k g m₁ m₂ : ℕ) {h : ℕ → ℕ → ℕ → ℂ} (hh : ∀ d r c, conj (h d r c) = h d r c) :
    wGen B k g m₂ m₁ h = conj (wGen B k g m₁ m₂ h) := by
  unfold wGen
  rw [map_sum]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [map_mul, map_sum, map_intCast]
  congr 1
  refine sum_congr rfl fun r _ ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [show k * g * (m₂ * m₁) = k * g * (m₁ * m₂) by ring]
  split_ifs
  · simp only [map_mul, conj_indC, conj_kap0, hh, Complex.conj_conj]
    rw [indC_comm m₂ m₁]
    ring
  · simp

/-- `Y_c(g) = 4·2^{J₀(g)+1}/(kQ)`, the conductor cut of `S^{(0)}_{∞,1}` for the gcd `g`. -/
noncomputable def Ycut (Q : ℝ) (k : ℕ) (J₀ : ℕ → ℕ) (g : ℕ) : ℝ := 4 * 2 ^ (J₀ g + 1) / (k * Q)

/-- The weight of `𝒟`: `1[c d r₀ ≤ Y] − 1[r₀ c ≤ Y_c]`. -/
noncomputable def hDw (Q Y : ℝ) (k : ℕ) (J₀ : ℕ → ℕ) (g d r c : ℕ) : ℂ :=
  (if ((c * (d * r) : ℕ) : ℝ) ≤ Y then 1 else 0) -
    (if ((r * c : ℕ) : ℝ) ≤ Ycut Q k J₀ g then 1 else 0)

/-- The `𝒟` weight `R_𝒟(g; m₁, m₂) = W(log m₁ − log m₂) 𝒲[h_𝒟]`. -/
noncomputable def RD (w : YWeight) (Q T Y : ℝ) (k B : ℕ) (J₀ : ℕ → ℕ) (g m₁ m₂ : ℕ) : ℂ :=
  wHat w T (Real.log m₁ - Real.log m₂) * wGen B k g m₁ m₂ (hDw Q Y k J₀ g)

/-- The `S^{(0)}_{∞,2}` weight. -/
noncomputable def ROm (w : YWeight) (Q T : ℝ) (k B : ℕ) (J₀ : ℕ → ℕ) (g m₁ m₂ : ℕ) : ℂ :=
  if m₂ < m₁ then
    wHat w T (Real.log m₁ - Real.log m₂) *
      wGen B k g m₁ m₂ (fun _ r c ↦ hOm Q k (J₀ g) (m₁ - m₂) (r * c))
  else 0

/-- The far weight (zero unless `m₁ − m₂ > 2^{J₀(g)}`). -/
noncomputable def Rfar (w : YWeight) (Q T : ℝ) (k B J : ℕ) (J₀ : ℕ → ℕ) (g m₁ m₂ : ℕ) : ℂ :=
  if m₂ < m₁ then
    wHat w T (Real.log m₁ - Real.log m₂) *
      wGen B k g m₁ m₂ (fun _ r c ↦ (if ((r * c : ℕ) : ℝ) ≤ Ycut Q k J₀ g then 1 else 0) -
        hJ Q k J (m₁ - m₂) (r * c) - hOm Q k (J₀ g) (m₁ - m₂) (r * c))
  else 0

/-- The symmetrised non-`𝒟` weight. -/
noncomputable def Rsym (w : YWeight) (Q T : ℝ) (k B J : ℕ) (J₀ : ℕ → ℕ) (g m₁ m₂ : ℕ) : ℂ :=
  ROm w Q T k B J₀ g m₁ m₂ + Rfar w Q T k B J J₀ g m₁ m₂ +
    conj (ROm w Q T k B J₀ g m₂ m₁ + Rfar w Q T k B J J₀ g m₂ m₁)

theorem RD_swap (w : YWeight) (Q T Y : ℝ) (k B : ℕ) (J₀ : ℕ → ℕ) (g m₁ m₂ : ℕ) :
    RD w Q T Y k B J₀ g m₂ m₁ = conj (RD w Q T Y k B J₀ g m₁ m₂) := by
  unfold RD
  rw [map_mul, ← wHat_neg, neg_sub, wGen_swap]
  intro d r c
  unfold hDw
  split_ifs <;> simp

open scoped Classical in
/-- **The per-pair decomposition** for `y₁x₂ < x₁y₂`:
`W (a_small − a_∞) = R_𝒟 + R_Ω + R_far` at the true gcd. -/
theorem pair_decomp (w : YWeight) {N Q T Y : ℝ} {k B J : ℕ} (J₀ : ℕ → ℕ) {x y : ℕ × ℕ}
    (hx : x ∈ pairs N) (hy : y ∈ pairs N) (hlt : y.1 * x.2 < x.1 * y.2) (hk : k ≠ 0)
    (hxk : Nat.Coprime (x.1 * x.2) k) (hY : Y ≤ 2 * Q) (hB : ⌊2 * Q⌋₊ ≤ B) (hDB : x.1 * y.2 ≤ B) :
    wHat w T (logRatio x y) * (aSmall Q Y k x y - aInf Q k B J x y) =
      RD w Q T Y k B J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
          (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) +
        ROm w Q T k B J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
          (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) +
        Rfar w Q T k B J J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
          (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) := by
  obtain ⟨h1, h2, hG⟩ := pair_facts hx hy
  have hm : mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y < mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y := by
    rw [h1, h2] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
  rw [aSmall_eq_wGen hx hy hlt hk hxk hY hB hDB, aInf_eq_wGen, ← logRatio_eq_mOne_mTwo hx hy]
  unfold RD ROm Rfar
  rw [if_pos hm, if_pos hm, ← mul_add, ← mul_add, wGen_sub, wGen_add, wGen_add]
  congr 1
  refine wGen_congr fun d r c ↦ ?_
  unfold hDw
  ring

theorem mOne_swap (g₁ g₂ : ℕ) (x y : ℕ × ℕ) : mOne g₁ g₂ y x = mTwo g₁ g₂ x y := rfl
theorem mTwo_swap (g₁ g₂ : ℕ) (x y : ℕ × ℕ) : mTwo g₁ g₂ y x = mOne g₁ g₂ x y := rfl

theorem Rsym_self (w : YWeight) (Q T : ℝ) (k B J : ℕ) (J₀ : ℕ → ℕ) (g m : ℕ) :
    Rsym w Q T k B J J₀ g m m = 0 := by
  unfold Rsym ROm Rfar
  simp

theorem Rsym_swap (w : YWeight) (Q T : ℝ) (k B J : ℕ) (J₀ : ℕ → ℕ) (g m₁ m₂ : ℕ) :
    Rsym w Q T k B J J₀ g m₂ m₁ = conj (Rsym w Q T k B J J₀ g m₁ m₂) := by
  unfold Rsym
  simp only [map_add, Complex.conj_conj]
  ring

open scoped Classical in
/-- **The symmetrised off-diagonal main difference as one pair sum.** -/
theorem offD_add_conj_eq (w : YWeight) {N Q T Y : ℝ} {k B J : ℕ} (J₀ : ℕ → ℕ) (α : ℕ × ℕ → ℂ)
    (hα : ∀ x, ¬ Nat.Coprime (x.1 * x.2) k → α x = 0) (hk : k ≠ 0) (hY : Y ≤ 2 * Q)
    (hB : ⌊2 * Q⌋₊ ≤ B) (hNB : ⌊N⌋₊ * ⌊N⌋₊ ≤ B) :
    offD w Q T N Y k B J α + conj (offD w Q T N Y k B J α) =
      (∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
        (RD w Q T Y k B J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) +
          Rsym w Q T k B J J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y))) -
      ∑ x ∈ pairs N, α x * conj (α x) *
        RD w Q T Y k B J₀ (Nat.gcd x.1 x.1 * Nat.gcd x.2 x.2)
          (mOne (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x)
          (mTwo (Nat.gcd x.1 x.1) (Nat.gcd x.2 x.2) x x) := by
  set G : ℕ × ℕ → ℕ × ℕ → ℕ := fun x y ↦ Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2 with hGd
  set M1 : ℕ × ℕ → ℕ × ℕ → ℕ := fun x y ↦ mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y with hM1
  set M2 : ℕ × ℕ → ℕ × ℕ → ℕ := fun x y ↦ mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y with hM2
  set tF : ℕ × ℕ → ℕ × ℕ → ℂ := fun x y ↦ α x * conj (α y) *
    (RD w Q T Y k B J₀ (G x y) (M1 x y) (M2 x y) + Rsym w Q T k B J J₀ (G x y) (M1 x y) (M2 x y))
    with htF
  have hGs : ∀ x y, G y x = G x y := fun x y ↦ by simp only [hGd, Nat.gcd_comm]
  have hM1s : ∀ x y, M1 y x = M2 x y := fun x y ↦ by simp only [hM1, hM2, Nat.gcd_comm]; rfl
  have hM2s : ∀ x y, M2 y x = M1 x y := fun x y ↦ by simp only [hM1, hM2, Nat.gcd_comm]; rfl
  have tFs : ∀ a b, tF b a = conj (tF a b) := by
    intro a b
    simp only [htF]
    rw [hGs a b, hM1s a b, hM2s a b, RD_swap, Rsym_swap]
    simp only [map_mul, map_add, Complex.conj_conj]
    ring
  -- the lower part is `offD`
  have hlow : ∀ x ∈ pairs N, ∀ y ∈ pairs N, y.1 * x.2 < x.1 * y.2 →
      tF x y = α x * conj (α y) * wHat w T (logRatio x y) *
        (aSmall Q Y k x y - aInf Q k B J x y) := by
    intro x hx y hy hlt
    obtain ⟨h1, h2, hG⟩ := pair_facts hx hy
    have hm : M2 x y < M1 x y := by
      simp only [hM1, hM2]; rw [h1, h2] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
    by_cases hax : α x = 0
    · simp [htF, hax]
    have hxk : Nat.Coprime (x.1 * x.2) k := by by_contra h; exact hax (hα x h)
    have hDB : x.1 * y.2 ≤ B := by
      obtain ⟨hx1, -, -⟩ := mem_pairs hx
      have a1 : x.1 ≤ ⌊N⌋₊ := ((mem_pairs_iff.1 hx).1).2
      have a2 : y.2 ≤ ⌊N⌋₊ := ((mem_pairs_iff.1 hy).2.1).2
      exact (Nat.mul_le_mul a1 a2).trans hNB
    rw [mul_assoc (α x * conj (α y)), pair_decomp w J₀ hx hy hlt hk hxk hY hB hDB]
    simp only [htF]
    congr 1
    unfold Rsym
    have e1 : ROm w Q T k B J₀ (G x y) (M2 x y) (M1 x y) = 0 := by
      unfold ROm; rw [if_neg (not_lt.2 hm.le)]
    have e2 : Rfar w Q T k B J J₀ (G x y) (M2 x y) (M1 x y) = 0 := by
      unfold Rfar; rw [if_neg (not_lt.2 hm.le)]
    rw [e1, e2]; simp only [add_zero, _root_.map_zero]
    exact (add_assoc _ _ _).symm
  have split : ∀ x y : ℕ × ℕ, tF x y =
      (if x.1 * y.2 = y.1 * x.2 then tF x y else 0) +
      (if y.1 * x.2 < x.1 * y.2 then tF x y else 0) +
      (if x.1 * y.2 < y.1 * x.2 then tF x y else 0) := by
    intro x y
    rcases lt_trichotomy (x.1 * y.2) (y.1 * x.2) with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have hdiag : ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      (if x.1 * y.2 = y.1 * x.2 then tF x y else 0) =
      ∑ x ∈ pairs N, α x * conj (α x) * RD w Q T Y k B J₀ (G x x) (M1 x x) (M2 x x) := by
    refine sum_congr rfl fun x hx ↦ ?_
    rw [sum_eq_single x]
    · rw [if_pos rfl]
      simp only [htF]
      rw [show M2 x x = M1 x x from rfl, Rsym_self, add_zero]
    · intro y hy hyx
      rw [if_neg]
      intro h
      exact hyx (eq_of_mul_eq (coprime_of_mem_pairs hx) (coprime_of_mem_pairs hy) h).symm
    · intro hx'; exact absurd hx hx'
  have hlowS : ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      (if y.1 * x.2 < x.1 * y.2 then tF x y else 0) = offD w Q T N Y k B J α := by
    unfold offD
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    split_ifs with h
    · rw [hlow x hx y hy h]
    · rfl
  have hupS : ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      (if x.1 * y.2 < y.1 * x.2 then tF x y else 0) = conj (offD w Q T N Y k B J α) := by
    rw [← hlowS, sum_comm, map_sum]
    refine sum_congr rfl fun y hy ↦ ?_
    rw [map_sum]
    refine sum_congr rfl fun x hx ↦ ?_
    split_ifs with h
    · exact tFs y x
    · simp
  rw [show (∑ x ∈ pairs N, ∑ y ∈ pairs N, α x * conj (α y) *
        (RD w Q T Y k B J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y) +
          Rsym w Q T k B J J₀ (Nat.gcd x.1 y.1 * Nat.gcd x.2 y.2)
            (mOne (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y)
            (mTwo (Nat.gcd x.1 y.1) (Nat.gcd x.2 y.2) x y))) =
      ∑ x ∈ pairs N, ∑ y ∈ pairs N, tF x y from rfl]
  rw [show ∑ x ∈ pairs N, ∑ y ∈ pairs N, tF x y = _ from
    sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ split x y]
  simp only [sum_add_distrib]
  rw [hdiag, hlowS, hupS]
  ring

end Young.Hybrid
