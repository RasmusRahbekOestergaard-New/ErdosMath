/-
Lemma 4.1, the multiplier stage: a false congruence passes the rounding hash for few multipliers.

With `h_b(x) = ⌊g (bx mod r)/r⌋`, a triple with `X + Y − Z ≢ 0 (mod r)` passes the test
`h_b(X) + h_b(Y) − h_b(Z) ∈ {0, −1} (mod g)` for at most `4r/g + 1` of the `r` multipliers
`b ∈ [0, r)`. The paper's bound is "a fraction at most `6/g` of multipliers".

* `pass_window`: a passing multiplier puts `w = b(X + Y − Z) mod r` within `2r/g` of `0` or `r`.
* `card_window_le`: at most `4r/g + 1` residues `w ∈ [0, r)` lie in that window.
* `card_pass_le`: `g · #{b < r : b passes} ≤ 4r + g` when `X + Y − Z` is coprime to `r`.
-/
import Mathlib
import MinPlusLiu.Filter

namespace MinPlusLiu

open Finset

/-- The rounding-hash test of Lemma 4.1: `h(X) + h(Y) − h(Z) ∈ {0, −1} (mod g)`. -/
def HashPasses (g r b X Y Z : ℤ) : Prop :=
  roundHash g r b X + roundHash g r b Y - roundHash g r b Z ≡ 0 [ZMOD g] ∨
    roundHash g r b X + roundHash g r b Y - roundHash g r b Z ≡ -1 [ZMOD g]

/-- A multiplier passing the test puts `w = b(X + Y − Z) mod r` within `2r/g` of `0` or of `r`. -/
theorem pass_window (g r b X Y Z : ℤ) (hg : 2 ≤ g) (hr : 0 < r) (hpass : HashPasses g r b X Y Z) :
    g * (b * (X + Y - Z) % r) < 2 * r ∨ g * (r - b * (X + Y - Z) % r) < 2 * r := by
  set x := b * X % r
  set y := b * Y % r
  set z := b * Z % r
  set w := b * (X + Y - Z) % r
  have hx0 : 0 ≤ x := Int.emod_nonneg _ hr.ne'
  have hy0 : 0 ≤ y := Int.emod_nonneg _ hr.ne'
  have hz0 : 0 ≤ z := Int.emod_nonneg _ hr.ne'
  have hw0 : 0 ≤ w := Int.emod_nonneg _ hr.ne'
  have hw1 : w < r := Int.emod_lt_of_pos _ hr
  -- `x + y − z ≡ w (mod r)`
  obtain ⟨k, hk⟩ : r ∣ (x + y - z) - w := by
    have h1 : x ≡ b * X [ZMOD r] := Int.mod_modEq _ _
    have h2 : y ≡ b * Y [ZMOD r] := Int.mod_modEq _ _
    have h3 : z ≡ b * Z [ZMOD r] := Int.mod_modEq _ _
    have h4 : w ≡ b * (X + Y - Z) [ZMOD r] := Int.mod_modEq _ _
    have : x + y - z ≡ w [ZMOD r] := by
      have := (h1.add h2).sub h3
      calc x + y - z ≡ b * X + b * Y - b * Z [ZMOD r] := this
        _ = b * (X + Y - Z) := by ring
        _ ≡ w [ZMOD r] := h4.symm
    exact (Int.ModEq.dvd this.symm)
  -- the floors of `g x / r`, `g y / r`, `g z / r`
  have ex := Int.emod_add_mul_ediv (g * x) r
  have ey := Int.emod_add_mul_ediv (g * y) r
  have ez := Int.emod_add_mul_ediv (g * z) r
  have ax0 := Int.emod_nonneg (g * x) hr.ne'
  have ay0 := Int.emod_nonneg (g * y) hr.ne'
  have az0 := Int.emod_nonneg (g * z) hr.ne'
  have ax1 := Int.emod_lt_of_pos (g * x) hr
  have ay1 := Int.emod_lt_of_pos (g * y) hr
  have az1 := Int.emod_lt_of_pos (g * z) hr
  set d := g * x / r + g * y / r - g * z / r with hd
  have hdX : roundHash g r b X + roundHash g r b Y - roundHash g r b Z = d := rfl
  set s := g * x % r + g * y % r - g * z % r
  -- `g w = r (d − g k) + s`
  have hgw : g * w = r * (d - g * k) + s := by
    have : g * w = g * (x + y - z) - g * (r * k) := by rw [← hk]; ring
    rw [this]
    have : g * (x + y - z) = (g * x % r + r * (g * x / r)) + (g * y % r + r * (g * y / r))
        - (g * z % r + r * (g * z / r)) := by rw [ex, ey, ez]; ring
    rw [this]; simp only [hd, s]; ring
  -- `g w ∈ [0, g r)`
  have hgw0 : 0 ≤ g * w := mul_nonneg (by linarith) hw0
  have hgw1 : g * w < g * r := mul_lt_mul_of_pos_left hw1 (by linarith)
  -- write `d = g m` or `d = g m − 1`
  have hcases : ∃ j : ℤ, g * w = r * g * j + s ∨ g * w = r * g * j + (s - r) := by
    rw [HashPasses, hdX] at hpass
    rcases hpass with h | h
    · obtain ⟨m, hm⟩ := (Int.modEq_zero_iff_dvd.mp h)
      exact ⟨m - k, Or.inl (by rw [hgw, hm]; ring)⟩
    · obtain ⟨m, hm⟩ := (Int.ModEq.dvd h.symm)
      refine ⟨m - k, Or.inr ?_⟩
      rw [hgw]
      have : d = g * m - 1 := by linarith
      rw [this]; ring
  obtain ⟨j, hj⟩ := hcases
  have hrg : 2 * r ≤ r * g := by nlinarith
  have hgr : g * r = r * g := by ring
  have hgrw : g * (r - w) = g * r - g * w := by ring
  have hs1 : -r < s := by linarith
  have hs2 : s < 2 * r := by linarith
  rcases lt_trichotomy j 0 with hj0 | rfl | hj0
  · exfalso
    have hjm : j ≤ -1 := by omega
    have : r * g * j ≤ -(r * g) := by
      have := mul_le_mul_of_nonneg_left hjm (by positivity : (0 : ℤ) ≤ r * g)
      linarith
    rcases hj with hj | hj <;> linarith
  · left; rcases hj with hj | hj <;> (simp at hj; linarith)
  · rcases lt_or_ge j 2 with hj1 | hj1
    · have : j = 1 := by omega
      subst this
      right; rcases hj with hj | hj <;> (simp at hj; linarith)
    · exfalso
      have : 2 * (r * g) ≤ r * g * j := by
        have := mul_le_mul_of_nonneg_left hj1 (by positivity : (0 : ℤ) ≤ r * g)
        linarith
      rcases hj with hj | hj <;> linarith

/-- At most `4r/g + 1` residues `w ∈ [0, r)` satisfy `g w < 2r` or `g (r − w) < 2r`. -/
theorem card_window_le (g r : ℕ) (hg : 0 < g) :
    g * ((range r).filter (fun w => g * w < 2 * r ∨ g * (r - w) < 2 * r)).card ≤ 4 * r + g := by
  set W := (range r).filter (fun w => g * w < 2 * r ∨ g * (r - w) < 2 * r)
  have hsub : W ⊆ range (2 * r / g + 1) ∪ (Icc (r - 2 * r / g) r) := by
    intro w hw
    rw [Finset.mem_filter, Finset.mem_range] at hw
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    rcases hw.2 with h | h
    · left
      have : w ≤ 2 * r / g := (Nat.le_div_iff_mul_le hg).mpr (by nlinarith)
      omega
    · right
      have : r - w ≤ 2 * r / g := (Nat.le_div_iff_mul_le hg).mpr (by nlinarith)
      omega
  -- the second interval meets `range r` in at most `2r/g` points
  have hsub2 : W ⊆ range (2 * r / g + 1) ∪ (Ico (r - 2 * r / g) r) := by
    intro w hw
    have h1 := hsub hw
    have hwr : w < r := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
    rw [Finset.mem_union, Finset.mem_Icc] at h1
    rw [Finset.mem_union, Finset.mem_Ico]
    rcases h1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, hwr⟩
  have hc := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
  rw [Finset.card_range, Nat.card_Ico] at hc
  have hdiv : g * (2 * r / g) ≤ 2 * r := Nat.mul_div_le (2 * r) g
  generalize 2 * r / g = q at hc hdiv
  have hc' : W.card ≤ q + 1 + q := by omega
  calc g * W.card ≤ g * (q + 1 + q) := Nat.mul_le_mul_left _ hc'
    _ = 2 * (g * q) + g := by ring
    _ ≤ 4 * r + g := by omega

open Classical in
/-- Lemma 4.1, multiplier stage: if `X + Y − Z` is coprime to `r` (a false congruence modulo a
prime `r`), then at most `(4r + g)/g` of the multipliers `b ∈ [0, r)` pass the rounding-hash test,
a fraction at most `4/g + 1/r`. -/
theorem card_pass_le (g : ℤ) (r : ℕ) (X Y Z : ℤ) (hg : 2 ≤ g) (hr : 0 < r)
    (hcop : IsCoprime (X + Y - Z) (r : ℤ)) :
    g * (((range r).filter (fun b : ℕ => HashPasses g r (b : ℤ) X Y Z)).card : ℤ) ≤ 4 * r + g := by
  set e := X + Y - Z
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  set Pb := (range r).filter (fun b : ℕ => HashPasses g r (b : ℤ) X Y Z)
  let f : ℕ → ℕ := fun b => ((b : ℤ) * e % r).toNat
  set gN := g.toNat
  have hgN : (gN : ℤ) = g := Int.toNat_of_nonneg (by linarith)
  -- `f` maps passing multipliers into the window, injectively
  have hmaps : ∀ b ∈ Pb, f b ∈ (range r).filter (fun w => gN * w < 2 * r ∨ gN * (r - w) < 2 * r) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    have hw0 : 0 ≤ (b : ℤ) * e % r := Int.emod_nonneg _ hr'.ne'
    have hw1 : (b : ℤ) * e % r < r := Int.emod_lt_of_pos _ hr'
    have hfw : ((f b : ℕ) : ℤ) = (b : ℤ) * e % r := Int.toNat_of_nonneg hw0
    have hwin := pass_window g r b X Y Z hg hr' hb.2
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rcases hwin with h | h
    · left
      have : ((gN * f b : ℕ) : ℤ) < ((2 * r : ℕ) : ℤ) := by
        push_cast; rw [hgN, hfw]; exact h
      exact_mod_cast this
    · right
      have hle : f b ≤ r := by omega
      have : ((gN * (r - f b) : ℕ) : ℤ) < ((2 * r : ℕ) : ℤ) := by
        push_cast [hle]; rw [hgN, hfw]; exact h
      exact_mod_cast this
  have hinj : Set.InjOn f Pb := by
    intro b₁ h₁ b₂ h₂ he
    have hb₁ : b₁ < r := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
    have hb₂ : b₂ < r := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
    have e1 : 0 ≤ (b₁ : ℤ) * e % r := Int.emod_nonneg _ hr'.ne'
    have e2 : 0 ≤ (b₂ : ℤ) * e % r := Int.emod_nonneg _ hr'.ne'
    have heq : (b₁ : ℤ) * e % r = (b₂ : ℤ) * e % r := by
      have := congrArg (fun n : ℕ => (n : ℤ)) he
      simpa [f, Int.toNat_of_nonneg e1, Int.toNat_of_nonneg e2] using this
    have hdvd : (r : ℤ) ∣ ((b₁ : ℤ) - b₂) * e := by
      have := Int.ModEq.dvd (show (b₂ : ℤ) * e ≡ (b₁ : ℤ) * e [ZMOD r] from heq.symm)
      rw [show (b₁ : ℤ) * e - (b₂ : ℤ) * e = ((b₁ : ℤ) - b₂) * e by ring] at this
      exact this
    have hd : (r : ℤ) ∣ (b₁ : ℤ) - b₂ := hcop.symm.dvd_of_dvd_mul_right hdvd
    have hlt : |(b₁ : ℤ) - b₂| < r := by rw [abs_lt]; constructor <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hd hlt
    omega
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  have hwin := card_window_le gN r (by omega)
  have : ((gN * Pb.card : ℕ) : ℤ) ≤ ((4 * r + gN : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_le_mul_left gN hcard).trans hwin
  push_cast at this
  rw [hgN] at this
  exact this

end MinPlusLiu
