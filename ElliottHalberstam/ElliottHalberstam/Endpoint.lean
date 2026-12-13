import ElliottHalberstam.Basic

/-!
# The endpoint: the sum over all `q ≤ x`

`FriedlanderGranvilleStatement` (the shape used in formal-conjectures) says that the
Elliott–Halberstam bound fails when the sum runs over **all** `q ≤ x`. In that form the statement
is elementary, and we prove it here (`friedlanderGranvilleStatement`).

The reason: let `q` be a prime with `π(x) + 1 < q ≤ x`. There are `q - 1 > π(x)` reduced classes
mod `q` but only `π(x)` primes up to `x`, so some reduced class contains no prime `≤ x`, while
the class of `2` contains one. Whatever `π(x)/φ(q)` is, it differs from `0` or from a number
`≥ 1` by at least `1/2`, so `E(x; q) ≥ 1/2` (`half_le_E`). There are at least `π(x)/2 - 2` such
primes `q`, so `∑_{q ≤ x} E(x; q) ≥ π(x)/4 - 1` (`sum_E_Icc_ge`), and by Chebyshev's lower bound
`π(x) ≫ x / log x` this is not `O(x / (log x)^2)`.

The theorem Friedlander and Granville actually proved is much deeper: the bound already fails with
the sum over `q ≤ x / (log x)^B`, for every `B`. That is stated (not proved) as
`FriedlanderGranvilleStrongStatement`.
-/

open Finset Real

namespace ElliottHalberstam

/-- If `q` is an odd prime with `π(x) + 1 < q` and `2 ≤ x`, then `E(x; q) ≥ 1/2`. -/
theorem half_le_E {x q : ℕ} (hq : q.Prime) (hx : 2 ≤ x) (hqx : Nat.primeCounting x + 1 < q) :
    1 / 2 ≤ E x q := by
  have : Fact q.Prime := ⟨hq⟩
  have hpi1 : 1 ≤ Nat.primeCounting x :=
    (by decide : 1 ≤ Nat.primeCounting 2).trans (Nat.monotone_primeCounting hx)
  have hbdd : BddAbove (Set.range fun a : (ZMod q)ˣ ↦
      |(primeCountingMod x q a : ℝ) - (Nat.primeCounting x : ℝ) / (q.totient : ℝ)|) :=
    (Set.finite_range _).bddAbove
  set m : ℝ := (Nat.primeCounting x : ℝ) / (q.totient : ℝ) with hm
  -- the class of `2` contains a prime
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 (by omega)
  have h2 : 1 ≤ primeCountingMod x q (ZMod.unitOfCoprime 2 hcop) := by
    rw [primeCountingMod, Nat.succ_le_iff, card_pos]
    exact ⟨2, mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨hx, Nat.prime_two⟩, rfl⟩⟩
  -- some reduced class contains no prime
  obtain ⟨u, hu⟩ : ∃ u : (ZMod q)ˣ, primeCountingMod x q u = 0 := by
    by_contra hne
    push Not at hne
    have hsub : (univ : Finset (ZMod q)ˣ).image Units.val ⊆
        (Nat.primesLE x).image (Nat.cast : ℕ → ZMod q) := by
      intro a ha
      obtain ⟨u, -, rfl⟩ := mem_image.1 ha
      obtain ⟨p, hp⟩ := card_pos.1 (Nat.pos_of_ne_zero (hne u))
      rw [mem_filter] at hp
      exact mem_image.2 ⟨p, hp.1, hp.2⟩
    have hcard := (card_le_card hsub).trans card_image_le
    rw [card_image_of_injective _ Units.val_injective, card_univ, ZMod.card_units_eq_totient,
      Nat.totient_prime hq, Nat.primesLE_card_eq_primeCounting] at hcard
    omega
  rcases le_or_gt m (1 / 2) with hle | hgt
  · refine le_trans ?_ (le_ciSup hbdd (ZMod.unitOfCoprime 2 hcop))
    have : (1 : ℝ) ≤ primeCountingMod x q (ZMod.unitOfCoprime 2 hcop) := by exact_mod_cast h2
    exact (le_abs_self _).trans' (by linarith)
  · refine le_trans ?_ (le_ciSup hbdd u)
    simp only [hu, Nat.cast_zero, zero_sub, abs_neg]
    exact (le_abs_self _).trans' hgt.le

/-- `∑_{q ≤ x} E(x; q) ≥ π(x)/4 - 1` for `x ≥ 2`. -/
theorem sum_E_Icc_ge {x : ℕ} (hx : 2 ≤ x) :
    (Nat.primeCounting x : ℝ) / 4 - 1 ≤ ∑ q ∈ Icc 1 x, E x q := by
  set S : Finset ℕ := Nat.primesLE x \ Nat.primesLE (Nat.primeCounting x + 1) with hS
  have hmem : ∀ q ∈ S, q.Prime ∧ q ≤ x ∧ Nat.primeCounting x + 1 < q := by
    intro q hq
    simp only [hS, mem_sdiff, Nat.mem_primesLE] at hq
    exact ⟨hq.1.2, hq.1.1, by by_contra hc; exact hq.2 ⟨by omega, hq.1.2⟩⟩
  have hsub : S ⊆ Icc 1 x := fun q hq ↦
    mem_Icc.2 ⟨(hmem q hq).1.one_lt.le, (hmem q hq).2.1⟩
  have hcard : Nat.primeCounting x - (Nat.primeCounting x / 2 + 2) ≤ #S := by
    refine le_trans ?_ (le_card_sdiff _ _)
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
    rcases Nat.eq_zero_or_pos (Nat.primeCounting x) with h0 | hpos
    · omega
    have h := Nat.primeCounting'_add_le (a := 2) (k := 3) (by norm_num) (by norm_num)
      (Nat.primeCounting x - 1)
    have h3 : Nat.primeCounting' 3 = 1 := by decide
    have ht : Nat.totient 2 = 1 := by decide
    have e : Nat.primeCounting (Nat.primeCounting x + 1)
        = Nat.primeCounting' (3 + (Nat.primeCounting x - 1)) := by
      rw [Nat.primeCounting]; congr 1; omega
    rw [h3, ht, ← e] at h
    omega
  have hcardR : (Nat.primeCounting x : ℝ) / 2 - 2 ≤ #S := by
    have : (Nat.primeCounting x : ℝ) ≤ #S + ((Nat.primeCounting x / 2 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (by omega : Nat.primeCounting x ≤ #S + Nat.primeCounting x / 2 + 2)
    have h2 : ((Nat.primeCounting x / 2 : ℕ) : ℝ) ≤ (Nat.primeCounting x : ℝ) / 2 :=
      Nat.cast_div_le
    linarith
  calc (Nat.primeCounting x : ℝ) / 4 - 1 ≤ ∑ _q ∈ S, (1 / 2 : ℝ) := by
        rw [sum_const, nsmul_eq_mul]; linarith
    _ ≤ ∑ q ∈ S, E x q :=
        sum_le_sum fun q hq ↦ half_le_E (hmem q hq).1 hx (hmem q hq).2.2
    _ ≤ ∑ q ∈ Icc 1 x, E x q :=
        sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦ E_nonneg x q

/-- Chebyshev's lower bound in a convenient form: `π(n) ≥ n / (2 log n)` for `n ≥ 18`. -/
theorem primeCounting_ge {n : ℕ} (hn : 18 ≤ n) :
    (n : ℝ) / (2 * Real.log n) ≤ Nat.primeCounting n := by
  have hn' : (18 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  refine le_trans ?_ (Chebyshev.pi_ge n)
  rw [div_le_div_iff₀ (by positivity) hlog]
  have h8 : Real.log ((n + 1) / 8) ≤ (n + 1) / 8 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) (by norm_num),
    show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h8
  have := Real.log_two_gt_d9
  have := Real.log_two_lt_d9
  have key : (n : ℝ) / 2 ≤ n * Real.log 2 - Real.log (n + 1) := by
    push_cast at h8
    nlinarith
  calc (n : ℝ) * Real.log n = (n : ℝ) / 2 * (2 * Real.log n) := by ring
    _ ≤ (n * Real.log 2 - Real.log (n + 1)) * (2 * Real.log n) :=
        mul_le_mul_of_nonneg_right key (by positivity)

/-- **The Elliott–Halberstam bound fails with the sum over all `q ≤ x`.** This is the statement
recorded as `FriedlanderGranvilleStatement`; in this form it is elementary. -/
theorem friedlanderGranvilleStatement : FriedlanderGranvilleStatement := by
  intro h
  obtain ⟨C, hC, hb⟩ := h 2 two_pos
  -- a large `x`, with `log x ≥ 16 C` and `x ≥ 2000`
  obtain ⟨x, hxdef⟩ : ∃ x : ℕ, x = ⌈Real.exp (16 * C)⌉₊ + 2000 := ⟨_, rfl⟩
  have hcast : (x : ℝ) = (⌈Real.exp (16 * C)⌉₊ : ℝ) + 2000 := by rw [hxdef]; push_cast; rfl
  have hx2000 : (2000 : ℝ) ≤ x := by
    linarith [Nat.cast_nonneg (α := ℝ) ⌈Real.exp (16 * C)⌉₊]
  have hxexp : Real.exp (16 * C) ≤ x := by
    linarith [Nat.le_ceil (Real.exp (16 * C))]
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogC : 16 * C ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).2 hxexp
  have hlog : 0 < Real.log x := by linarith
  have hxn : 2000 ≤ x := by omega
  -- `log x < x / 16`
  have hlogx : Real.log x < x / 16 := by
    have hs : Real.log (√x) ≤ √x - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_sqrt hxpos.le] at hs
    have hsq : √(x : ℝ) * √(x : ℝ) = x := Real.mul_self_sqrt hxpos.le
    have h32 : (32 : ℝ) < √x := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    nlinarith
  have hbound := hb x (by omega)
  have hsum := sum_E_Icc_ge (x := x) (by omega)
  have hpi := primeCounting_ge (n := x) (by omega)
  rw [Real.rpow_two] at hbound
  -- `x / (8 log x) - 1 ≤ C x / (log x)^2`, impossible
  have h1 : (x : ℝ) / (8 * Real.log x) - 1 ≤ C * x / Real.log x ^ 2 := by
    have : (x : ℝ) / (8 * Real.log x) = (x : ℝ) / (2 * Real.log x) / 4 := by ring
    linarith
  have h2 : C * x / Real.log x ^ 2 ≤ (x : ℝ) / (16 * Real.log x) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hxpos.le hlog.le]
  have h3 : (1 : ℝ) < (x : ℝ) / (16 * Real.log x) := by
    rw [one_lt_div (by positivity)]; linarith
  have h4 : (x : ℝ) / (8 * Real.log x) = 2 * ((x : ℝ) / (16 * Real.log x)) := by
    field_simp; ring
  linarith

/-- **Friedlander–Granville** [FG89], as a statement (not proved here): for every `B > 0` the
Elliott–Halberstam bound already fails with the sum over `q ≤ x / (log x)^B`. This, rather than
`FriedlanderGranvilleStatement`, is the real content of their theorem. -/
def FriedlanderGranvilleStrongStatement : Prop :=
  ∀ B : ℝ, 0 < B → ¬ ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
    ∑ q ∈ Icc 1 ⌊(x : ℝ) / Real.log x ^ B⌋₊, E x q ≤ C * x / Real.log x ^ A

/-- The strong form implies the weak one (the sum over more moduli is larger). -/
theorem FriedlanderGranvilleStrongStatement.weak (h : FriedlanderGranvilleStrongStatement) :
    FriedlanderGranvilleStatement := by
  intro hall
  refine h 1 one_pos fun A hA ↦ ?_
  obtain ⟨C, hC, hb⟩ := hall A hA
  refine ⟨C, hC, fun x hx ↦ le_trans ?_ (hb x hx)⟩
  refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right ?_) fun q _ _ ↦ E_nonneg x q
  have hx' : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hx'
  refine Nat.floor_le_of_le ?_
  rw [Real.rpow_one]
  exact div_le_self (by positivity) hlog

end ElliottHalberstam
