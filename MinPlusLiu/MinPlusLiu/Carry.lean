/-
Proposition 4.2, «A local witness for a false pass», equation (4):
with `cᵢ = xᵢ ⊕ yᵢ ⊕ zᵢ` and `c_m = 0`,
`x + y = z ⇔ c₀ = 0 and xᵢ + yᵢ + cᵢ = zᵢ + 2cᵢ₊₁ (0 ≤ i < m)`.
-/
import Mathlib

namespace MinPlusLiu

/-- Bit `i` of `x`, least significant first. -/
def bit (x i : ℕ) : ℕ := x / 2 ^ i % 2

theorem bit_le_one (x i : ℕ) : bit x i ≤ 1 := by
  unfold bit; have := Nat.mod_lt (x / 2 ^ i) (by norm_num : 2 > 0); omega

theorem bit_succ (x i : ℕ) : bit x (i + 1) = bit (x / 2) i := by
  simp [bit, pow_succ', Nat.div_div_eq_div_mul]

theorem bit_zero (x : ℕ) : bit x 0 = x % 2 := by simp [bit]

/-- The forced carry `cᵢ = xᵢ ⊕ yᵢ ⊕ zᵢ` for `i < m`, and `c_m = 0` (also beyond). -/
def carry (m x y z i : ℕ) : ℕ :=
  if i < m then (bit x i + bit y i + bit z i) % 2 else 0

/-- The bit equations of (4) with carry-in `cᵢₙ` in place of `c₀ = 0`. -/
def BitEqs (m x y z : ℕ) : Prop :=
  ∀ i < m, bit x i + bit y i + carry m x y z i = bit z i + 2 * carry m x y z (i + 1)

theorem carry_succ (m x y z i : ℕ) :
    carry (m + 1) x y z (i + 1) = carry m (x / 2) (y / 2) (z / 2) i := by
  simp [carry, bit_succ]

theorem carry_zero_succ (m x y z : ℕ) :
    carry (m + 1) x y z 0 = (x % 2 + y % 2 + z % 2) % 2 := by
  simp [carry, bit_zero]

/-- The generalisation with an arbitrary carry-in, proved by induction on `m`. -/
theorem add_eq_iff_carry_aux (m : ℕ) :
    ∀ x y z cin : ℕ, x < 2 ^ m → y < 2 ^ m → z < 2 ^ m → cin ≤ 1 →
      (x + y + cin = z ↔ carry m x y z 0 = cin ∧ BitEqs m x y z) := by
  induction m with
  | zero =>
    intro x y z cin hx hy hz _
    simp only [pow_zero, Nat.lt_one_iff] at hx hy hz
    subst hx hy hz
    simp [carry, BitEqs]; omega
  | succ m ih =>
    intro x y z cin hx hy hz hc
    have hx' : x / 2 < 2 ^ m := by rw [pow_succ] at hx; omega
    have hy' : y / 2 < 2 ^ m := by rw [pow_succ] at hy; omega
    have hz' : z / 2 < 2 ^ m := by rw [pow_succ] at hz; omega
    -- The bit equations for `m + 1` split into the one at `0` and those of the halves.
    have hsplit : BitEqs (m + 1) x y z ↔
        (x % 2 + y % 2 + carry (m + 1) x y z 0 = z % 2 + 2 * carry m (x / 2) (y / 2) (z / 2) 0) ∧
          BitEqs m (x / 2) (y / 2) (z / 2) := by
      constructor
      · intro h
        refine ⟨?_, fun i hi => ?_⟩
        · have := h 0 (by omega)
          simpa [bit_zero, carry_succ] using this
        · have := h (i + 1) (by omega)
          simpa [bit_succ, carry_succ] using this
      · rintro ⟨h0, h⟩ i hi
        rcases i with _ | i
        · simpa [bit_zero, carry_succ] using h0
        · have := h i (by omega)
          simpa [bit_succ, carry_succ] using this
    rw [hsplit, carry_zero_succ]
    have hc' : carry m (x / 2) (y / 2) (z / 2) 0 ≤ 1 := by
      unfold carry; split_ifs <;> omega
    constructor
    · intro h
      -- the carry out of position 0
      have key : x / 2 + y / 2 + (x % 2 + y % 2 + cin) / 2 = z / 2 := by omega
      have hco : (x % 2 + y % 2 + cin) / 2 ≤ 1 := by omega
      obtain ⟨h1, h2⟩ := (ih _ _ _ _ hx' hy' hz' hco).1 key
      refine ⟨by omega, ?_, h2⟩
      rw [h1]; omega
    · rintro ⟨h1, h2, h3⟩
      have := (ih _ _ _ _ hx' hy' hz' hc').2 ⟨rfl, h3⟩
      omega

/-- Equation (4), exactly as stated: for `x, y, z` on `m` bits,
`x + y = z ⇔ c₀ = 0 ∧ ∀ i < m, xᵢ + yᵢ + cᵢ = zᵢ + 2cᵢ₊₁`, with `cᵢ = xᵢ ⊕ yᵢ ⊕ zᵢ`, `c_m = 0`. -/
theorem add_eq_iff_carry (m x y z : ℕ) (hx : x < 2 ^ m) (hy : y < 2 ^ m) (hz : z < 2 ^ m) :
    x + y = z ↔ carry m x y z 0 = 0 ∧
      ∀ i < m, bit x i + bit y i + carry m x y z i = bit z i + 2 * carry m x y z (i + 1) := by
  simpa [BitEqs] using add_eq_iff_carry_aux m x y z 0 hx hy hz (by norm_num)

/-- «Each violation fixes one of constantly many patterns at one or two neighboring positions»:
a false pass violates `c₀ = 0` or a single bit equation, which reads only the bits of
`x, y, z` at positions `i` and `i + 1`. -/
theorem false_pass_local (m x y z : ℕ) (hx : x < 2 ^ m) (hy : y < 2 ^ m) (hz : z < 2 ^ m)
    (hne : x + y ≠ z) :
    (x % 2 + y % 2 + z % 2) % 2 ≠ 0 ∨
      ∃ i < m, bit x i + bit y i + carry m x y z i ≠ bit z i + 2 * carry m x y z (i + 1) := by
  rw [Ne, add_eq_iff_carry m x y z hx hy hz] at hne
  by_cases h0 : carry m x y z 0 = 0
  · right
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    exact hne ⟨h0, hc⟩
  · left
    rcases m with _ | m
    · simp [carry] at h0
    · rwa [carry_zero_succ] at h0

end MinPlusLiu
