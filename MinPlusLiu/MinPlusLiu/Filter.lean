/-
Lemma 4.1 (Short tests) and «Packing the tests»: the exact arithmetic facts used in the proof.

* `four_pow_le_primes`: «`C(2Q, Q) ≥ 2^{2Q}/(2Q+1)` and each prime contributes a factor at most
  `2Q`», so there are `Ω(Q / log Q)` primes up to `2Q`.
* `card_primeFactors_le`: «A nonzero residual has magnitude below `3 · 2^H` and hence at most
  `H + 2` distinct prime divisors.»
* `roundHash_sum`: with `h(x) = ⌊g (bx mod r)/r⌋`, a solution of `X + Y ≡ Z (mod r)` has
  `h(X) + h(Y) − h(Z) ∈ {0, −1} (mod g)`.
* `packed_add_iff`: mixed-radix packing without carries turns `t` coordinatewise tests into one
  congruence modulo the product of the radices.
-/
import Mathlib

namespace MinPlusLiu

open Finset

/-! ### Counting primes through the central binomial coefficient -/

/-- Lemma 4.1: `4^Q ≤ (2Q + 1) · (2Q)^{π(2Q)}`. Taking logarithms, at least
`(2Q log 2 − log(2Q+1)) / log(2Q)` primes lie below `2Q`. -/
theorem four_pow_le_primes (Q : ℕ) (hQ : 1 ≤ Q) :
    4 ^ Q ≤ (2 * Q + 1) * (2 * Q) ^ Nat.primeCounting (2 * Q) := by
  refine (Nat.four_pow_le_two_mul_add_one_mul_central_binom Q).trans ?_
  refine Nat.mul_le_mul_left _ ?_
  -- `C(2Q, Q) = ∏_{p} p ^ vₚ` with `p ^ vₚ ≤ 2Q` and `p ≤ 2Q`.
  have hpos : Nat.centralBinom Q ≠ 0 := (Nat.centralBinom_pos Q).ne'
  calc Nat.centralBinom Q
      = ∏ p ∈ (Nat.centralBinom Q).primeFactors, p ^ (Nat.centralBinom Q).factorization p :=
        (Nat.prod_factorization_pow_eq_self hpos).symm
    _ ≤ ∏ _p ∈ (Nat.centralBinom Q).primeFactors, 2 * Q := by
        refine prod_le_prod' fun p _ => ?_
        exact Nat.pow_factorization_choose_le (by omega)
    _ = (2 * Q) ^ (Nat.centralBinom Q).primeFactors.card := prod_const _
    _ ≤ (2 * Q) ^ Nat.primeCounting (2 * Q) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
        refine card_le_card fun p hp => ?_
        have hp' := Nat.prime_of_mem_primeFactors hp
        have hdvd : p ∣ (2 * Q).choose Q := Nat.dvd_of_mem_primeFactors hp
        have hle : p ≤ 2 * Q := by
          have hf : (2 * Q).choose Q ∣ (2 * Q).factorial :=
            ⟨Q.factorial * (2 * Q - Q).factorial, by
              rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial (by omega)]⟩
          exact (Nat.Prime.dvd_factorial hp').1 (hdvd.trans hf)
        simp only [mem_filter, mem_range]
        exact ⟨by omega, hp'⟩

/-- Lemma 4.1: a nonzero integer of magnitude below `3 · 2^H` has at most `H + 2` distinct prime
divisors (indeed at most `H + 1`). -/
theorem card_primeFactors_le (v : ℤ) (hv : v ≠ 0) (H : ℕ) (hlt : v.natAbs < 3 * 2 ^ H) :
    v.natAbs.primeFactors.card ≤ H + 2 := by
  have hn : v.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hv
  have h1 : 2 ^ v.natAbs.primeFactors.card ≤ v.natAbs := by
    calc 2 ^ v.natAbs.primeFactors.card = ∏ _p ∈ v.natAbs.primeFactors, 2 := by
          rw [prod_const]
      _ ≤ ∏ p ∈ v.natAbs.primeFactors, p :=
          prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ v.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd _)
  by_contra h
  push Not at h
  have : 2 ^ (H + 3) ≤ 2 ^ v.natAbs.primeFactors.card := Nat.pow_le_pow_right (by norm_num) h
  have : 2 ^ (H + 3) = 8 * 2 ^ H := by ring
  omega

/-! ### The rounding hash -/

/-- `h(x) = ⌊g · (b x mod r) / r⌋`. -/
def roundHash (g r b x : ℤ) : ℤ := g * (b * x % r) / r

private lemma ediv_add_cases (r u v : ℤ) (hr : 0 < r) :
    (u + v) / r = u / r + v / r ∨ (u + v) / r = u / r + v / r + 1 := by
  have hu := Int.emod_add_mul_ediv u r
  have hv := Int.emod_add_mul_ediv v r
  have h0u := Int.emod_nonneg u hr.ne'
  have h0v := Int.emod_nonneg v hr.ne'
  have hlu := Int.emod_lt_of_pos u hr
  have hlv := Int.emod_lt_of_pos v hr
  have key : u + v = (u % r + v % r) + r * (u / r + v / r) := by rw [mul_add]; linarith
  rw [key, Int.add_mul_ediv_left _ _ hr.ne']
  by_cases hs : u % r + v % r < r
  · left
    rw [Int.ediv_eq_zero_of_lt (by linarith) hs]; ring
  · right
    have : (u % r + v % r) / r = 1 := by
      rw [show u % r + v % r = (u % r + v % r - r) + r * 1 by ring,
        Int.add_mul_ediv_left _ _ hr.ne', Int.ediv_eq_zero_of_lt (by linarith) (by linarith)]
      rfl
    rw [this]; ring

/-- Lemma 4.1: «Every congruence passes»: if `X + Y ≡ Z (mod r)` then
`h(X) + h(Y) − h(Z) ∈ {0, −1, g, g − 1}`, i.e. `∈ {0, −1} (mod g)`. -/
theorem roundHash_sum (g r b X Y Z : ℤ) (hr : 0 < r)
    (hcong : X + Y ≡ Z [ZMOD r]) :
    let d := roundHash g r b X + roundHash g r b Y - roundHash g r b Z
    d = 0 ∨ d = -1 ∨ d = g ∨ d = g - 1 := by
  intro d
  set x := b * X % r
  set y := b * Y % r
  set z := b * Z % r
  have hx0 : 0 ≤ x := Int.emod_nonneg _ hr.ne'
  have hy0 : 0 ≤ y := Int.emod_nonneg _ hr.ne'
  have hz0 : 0 ≤ z := Int.emod_nonneg _ hr.ne'
  have hxr : x < r := Int.emod_lt_of_pos _ hr
  have hyr : y < r := Int.emod_lt_of_pos _ hr
  have hzr : z < r := Int.emod_lt_of_pos _ hr
  -- `x + y ≡ z (mod r)` with `0 ≤ x + y < 2r`
  have hc : (x + y) % r = z := by
    have : b * X + b * Y ≡ b * Z [ZMOD r] := by
      have := hcong.mul_left b; rwa [mul_add] at this
    simp only [x, y, z]
    rw [Int.add_emod_emod, Int.emod_add_emod]
    exact this
  have hxy : x + y = z ∨ x + y = z + r := by
    have h1 := Int.emod_add_mul_ediv (x + y) r
    rw [hc] at h1
    have hq0 : 0 ≤ (x + y) / r := Int.ediv_nonneg (by linarith) hr.le
    have hq1 : (x + y) / r < 2 := by
      rw [Int.ediv_lt_iff_lt_mul hr]; linarith
    interval_cases hq : (x + y) / r
    · left; linarith
    · right; linarith
  have hd : d = g * x / r + g * y / r - g * z / r := rfl
  rcases ediv_add_cases r (g * x) (g * y) hr with h | h <;>
  rcases hxy with e | e
  · have : g * x + g * y = g * z := by rw [← mul_add, e]
    rw [this] at h; left; rw [hd]; linarith
  · have : g * x + g * y = g * z + r * g := by rw [← mul_add, e]; ring
    rw [this, Int.add_mul_ediv_left _ _ hr.ne'] at h
    right; right; left; rw [hd]; linarith
  · have : g * x + g * y = g * z := by rw [← mul_add, e]
    rw [this] at h; right; left; rw [hd]; linarith
  · have : g * x + g * y = g * z + r * g := by rw [← mul_add, e]; ring
    rw [this, Int.add_mul_ediv_left _ _ hr.ne'] at h
    right; right; right; rw [hd]; linarith

theorem roundHash_sum_mod (g r b X Y Z : ℤ) (hr : 0 < r)
    (hcong : X + Y ≡ Z [ZMOD r]) :
    roundHash g r b X + roundHash g r b Y - roundHash g r b Z ≡ 0 [ZMOD g] ∨
      roundHash g r b X + roundHash g r b Y - roundHash g r b Z ≡ -1 [ZMOD g] := by
  rcases roundHash_sum g r b X Y Z hr hcong with h | h | h | h <;> rw [h]
  · left; rfl
  · right; rfl
  · left; exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  · right; exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩

/-! ### Packing in mixed radices -/

/-- The radix product `∏_{j < t} mⱼ`. -/
def radix (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => m 0 * radix (fun j => m (j + 1)) t

/-- Mixed-radix value `∑_{j<t} xⱼ ∏_{i<j} mᵢ`. -/
def pack (m x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => x 0 + m 0 * pack (fun j => m (j + 1)) (fun j => x (j + 1)) t

theorem pack_lt (t : ℕ) : ∀ (m x : ℕ → ℕ), (∀ j < t, x j < m j) → pack m x t < radix m t := by
  induction t with
  | zero => intro m x _; simp [pack, radix]
  | succ t ih =>
    intro m x h
    simp only [pack, radix]
    have h1 := ih (fun j => m (j + 1)) (fun j => x (j + 1)) fun j hj => h (j + 1) (by omega)
    have h0 := h 0 (by omega)
    nlinarith

theorem pack_add (t : ℕ) : ∀ (m x y : ℕ → ℕ),
    pack m (fun j => x j + y j) t = pack m x t + pack m y t := by
  induction t with
  | zero => intro m x y; simp [pack]
  | succ t ih =>
    intro m x y
    simp only [pack]
    rw [ih]; ring

theorem pack_inj (t : ℕ) : ∀ (m x z : ℕ → ℕ), (∀ j < t, x j < m j) → (∀ j < t, z j < m j) →
    pack m x t = pack m z t → ∀ j < t, x j = z j := by
  induction t with
  | zero => intro _ _ _ _ _ _ j hj; omega
  | succ t ih =>
    intro m x z hx hz he j hj
    simp only [pack] at he
    have hm0 : 0 < m 0 := by have := hx 0 (by omega); omega
    have hx0 := hx 0 (by omega)
    have hz0 := hz 0 (by omega)
    have e0 : x 0 = z 0 := by
      have := congrArg (· % m 0) he
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx0, Nat.mod_eq_of_lt hz0] at this
      exact this
    have e1 : pack (fun j => m (j + 1)) (fun j => x (j + 1)) t =
        pack (fun j => m (j + 1)) (fun j => z (j + 1)) t := by
      rw [e0] at he
      exact Nat.eq_of_mul_eq_mul_left hm0 (by omega)
    rcases j with _ | j
    · exact e0
    · exact ih _ _ _ (fun i hi => hx (i + 1) (by omega)) (fun i hi => hz (i + 1) (by omega)) e1 j
        (by omega)

/-- «Packing the tests»: if every digit sum `xⱼ + yⱼ` stays below the radix `mⱼ`, then
`pack x + pack y ≡ pack z (mod ∏ mⱼ)` holds exactly when `xⱼ + yⱼ = zⱼ` for every `j`. -/
theorem packed_add_iff (t : ℕ) (m x y z : ℕ → ℕ) (hxy : ∀ j < t, x j + y j < m j)
    (hz : ∀ j < t, z j < m j) :
    (pack m x t + pack m y t) % radix m t = pack m z t % radix m t ↔ ∀ j < t, x j + y j = z j := by
  rw [← pack_add, Nat.mod_eq_of_lt (pack_lt t m _ hxy), Nat.mod_eq_of_lt (pack_lt t m _ hz)]
  constructor
  · exact pack_inj t m _ z hxy hz
  · intro h
    have : (fun j => x j + y j) = fun j => if j < t then z j else x j + y j := by
      funext j; split_ifs with hj
      · exact h j hj
      · rfl
    clear this
    -- `pack` only reads the first `t` digits
    suffices ∀ (s : ℕ) (m a b : ℕ → ℕ), (∀ j < s, a j = b j) → pack m a s = pack m b s by
      exact this t m _ _ h
    intro s
    induction s with
    | zero => intros; rfl
    | succ s ih =>
      intro m a b hab
      simp only [pack]
      rw [hab 0 (by omega), ih _ _ _ fun j hj => hab (j + 1) (by omega)]

end MinPlusLiu
