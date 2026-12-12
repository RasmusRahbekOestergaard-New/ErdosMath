import ElliottHalberstam.Basic
import ElliottHalberstam.PowerClasses

/-!
# The `ϑ` form of Elliott–Halberstam, and its equivalence with the `ψ` form

With `ϑ(x; q, a) = ∑_{p ≤ x, p ≡ a (q)} log p` and
`E_ϑ(x; q) = max_{(a, q) = 1} |ϑ(x; q, a) − ϑ(x) / φ(q)|`, `EHLevelTheta θ` is the
Elliott–Halberstam bound for `E_ϑ`.

The main result is `ehLevelPsi_iff_ehLevelTheta`: for every `θ < 1`,
`EHLevelPsi θ ↔ EHLevelTheta θ`. The two error terms differ by the contribution of the proper
prime powers `p^k`, `k ≥ 2`. Each modulus sees at most about `√x` of them, which is not enough
once `q` ranges up to `x^θ` with `θ ≥ 1/2`; one has to use that a residue class mod `q` contains
few `k`-th powers on average over `q`. That is the pair-counting bound of
`ElliottHalberstam/PowerClasses.lean`; it gives (`sum_abs_EPsi_sub_ETheta_le`)

`∑_{q ≤ Q} |E_ψ(x; q) − E_ϑ(x; q)| ≪ ℓ² (Q T + x ℓ² / T) + √x ℓ³`, `ℓ = 2 + log x`,

for every `T ≥ 1`, and `T` a large power of `ℓ` makes this `≪ x / (log x)^A` when `Q ≤ x^θ`.
-/

open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-! ### Definitions -/

/-- `ϑ(x; q, a) = ∑_{p ≤ x, p ≡ a (mod q)} log p`. -/
noncomputable def thetaMod (x : ℝ) (q : ℕ) (a : ZMod q) : ℝ :=
  ∑ p ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ((p : ℕ) : ZMod q) = a ∧ p.Prime, Real.log p

/-- `E_ϑ(x; q) = max_{(a, q) = 1} |ϑ(x; q, a) − ϑ(x) / φ(q)|`. -/
noncomputable def ETheta (x : ℝ) (q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ, |thetaMod x q a - Chebyshev.theta x / (q.totient : ℝ)|

/-- `EH(θ)` in the `ϑ` form. -/
def EHLevelTheta (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
    ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, ETheta x q ≤ C * x / Real.log x ^ A

/-- The Elliott–Halberstam conjecture in the `ϑ` form (open). -/
def ElliottHalberstamConjectureTheta : Prop :=
  ∀ θ : ℝ, θ < 1 → EHLevelTheta θ

theorem ETheta_nonneg (x : ℝ) (q : ℕ) : 0 ≤ ETheta x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-! ### Proper prime powers in a residue class -/

/-- The proper prime powers `n ≤ X` in the class `a` mod `q`. -/
def properPowers (X q : ℕ) (a : ZMod q) : Finset ℕ :=
  {n ∈ Ioc 0 X | (((n : ℕ) : ZMod q) = a ∧ ¬ n.Prime) ∧ IsPrimePow n}

/-- `ψ(x; q, a) − ϑ(x; q, a)` is the sum of `Λ` over the proper prime powers in the class. -/
theorem psiMod_sub_thetaMod (x : ℝ) (q : ℕ) (a : ZMod q) :
    psiMod x q a - thetaMod x q a = ∑ n ∈ properPowers ⌊x⌋₊ q a, Λ n := by
  have h1 := sum_filter_add_sum_filter_not
    ({n ∈ Ioc (0 : ℕ) ⌊x⌋₊ | ((n : ℕ) : ZMod q) = a}) Nat.Prime (fun n ↦ Λ n)
  rw [filter_filter, filter_filter] at h1
  have h2 : ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ((n : ℕ) : ZMod q) = a ∧ n.Prime, Λ n
      = thetaMod x q a :=
    sum_congr rfl fun n hn ↦ vonMangoldt_apply_prime (mem_filter.1 hn).2.2
  have h3 : ∑ n ∈ properPowers ⌊x⌋₊ q a, Λ n
      = ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ((n : ℕ) : ZMod q) = a ∧ ¬ n.Prime, Λ n := by
    rw [properPowers, ← filter_filter]
    exact sum_filter_of_ne fun n _ hne ↦ vonMangoldt_ne_zero_iff.1 hne
  rw [psiMod, ← h1, h2, h3]
  ring

theorem psiMod_sub_thetaMod_nonneg (x : ℝ) (q : ℕ) (a : ZMod q) :
    0 ≤ psiMod x q a - thetaMod x q a := by
  rw [psiMod_sub_thetaMod]
  exact sum_nonneg fun _ _ ↦ vonMangoldt_nonneg

theorem psiMod_sub_thetaMod_le {x : ℝ} (hx : 1 ≤ x) (q : ℕ) (a : ZMod q) :
    psiMod x q a - thetaMod x q a ≤ Real.log x * #(properPowers ⌊x⌋₊ q a) := by
  rw [psiMod_sub_thetaMod, mul_comm, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun n hn ↦ ?_
  rw [properPowers, mem_filter, mem_Ioc] at hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1.1
  have hnx : (n : ℝ) ≤ x :=
    (Nat.cast_le.2 hn.1.2).trans (Nat.floor_le (by linarith))
  exact vonMangoldt_le_log.trans (Real.log_le_log (by linarith) hnx)

/-- The largest `y` with `y^k ≤ X`. -/
def kroot (k X : ℕ) : ℕ := Nat.findGreatest (fun y ↦ y ^ k ≤ X) X

theorem kroot_pow_le {k : ℕ} (hk : k ≠ 0) (X : ℕ) : kroot k X ^ k ≤ X :=
  Nat.findGreatest_spec (P := fun y ↦ y ^ k ≤ X) (Nat.zero_le X) (by simp [zero_pow hk])

theorem le_kroot {k X m : ℕ} (hk : k ≠ 0) (h : m ^ k ≤ X) : m ≤ kroot k X :=
  Nat.le_findGreatest ((Nat.le_self_pow hk m).trans h) h

/-- Every proper prime power is `m^k` with `2 ≤ k ≤ log₂ X`. -/
theorem card_properPowers_le (X q : ℕ) (a : ZMod q) :
    #(properPowers X q a) ≤
      ∑ k ∈ Icc 2 (Nat.log 2 X), #{m ∈ Icc 1 (kroot k X) | ((m ^ k : ℕ) : ZMod q) = a} := by
  have hsub : properPowers X q a ⊆ (Icc 2 (Nat.log 2 X)).biUnion fun k ↦
      ({m ∈ Icc 1 (kroot k X) | ((m ^ k : ℕ) : ZMod q) = a}).image (· ^ k) := by
    intro n hn
    rw [properPowers, mem_filter, mem_Ioc] at hn
    obtain ⟨⟨-, hnX⟩, ⟨hna, hnp⟩, hpp⟩ := hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
    have hk1 : k ≠ 1 := fun h ↦ hnp (by rw [h, pow_one]; exact hp)
    have hk0 : k ≠ 0 := by omega
    have hkL : k ≤ Nat.log 2 X :=
      Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left hp.two_le k).trans hnX)
    refine mem_biUnion.2 ⟨k, mem_Icc.2 ⟨by omega, hkL⟩, mem_image.2 ⟨p, ?_, rfl⟩⟩
    exact mem_filter.2 ⟨mem_Icc.2 ⟨hp.one_lt.le, le_kroot hk0 hnX⟩, hna⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun k _ ↦ card_image_le))

/-! ### Bounding the pair sums -/

theorem natLog_le {X : ℕ} {x : ℝ} (hx1 : 1 ≤ x) (hx : (X : ℝ) ≤ x) :
    (Nat.log 2 X : ℝ) ≤ 2 * Real.log x := by
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simpa using hlogx
  have h1 : ((2 : ℝ)) ^ Nat.log 2 X ≤ x := by
    have : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 hX.ne'
    exact (by exact_mod_cast this : ((2 : ℝ)) ^ Nat.log 2 X ≤ X).trans hx
  have h2 : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log x := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h1
  have := Real.log_two_gt_d9
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]

/-- The divisor sum over pairs of `k`-th powers up to `X` is `≤ 4 x (2 + log x)^2`. -/
theorem pairSum_le {k X : ℕ} (hk : 2 ≤ k) (hkL : k ≤ Nat.log 2 X) {x : ℝ} (hx : (X : ℝ) ≤ x) :
    ((∑ p ∈ Icc 1 (kroot k X) ×ˢ Icc 1 (kroot k X), #(p.2 ^ k - p.1 ^ k).divisors : ℕ) : ℝ) ≤
      4 * x * (2 + Real.log x) ^ 2 := by
  have hX : 1 ≤ X := by
    rcases Nat.eq_zero_or_pos X with rfl | h
    · simp at hkL; omega
    · exact h
  have hx1 : (1 : ℝ) ≤ x := (by exact_mod_cast hX : (1 : ℝ) ≤ X).trans hx
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  set y := kroot k X with hy
  have hyk : y ^ k ≤ X := kroot_pow_le (by omega) X
  set ℓ := 2 + Real.log x with hℓ
  rcases Nat.eq_zero_or_pos y with h0 | hypos
  · rw [h0]; simp; positivity
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hypos
  have hykR : (y : ℝ) ^ k ≤ x := (by exact_mod_cast hyk : (y : ℝ) ^ k ≤ X).trans hx
  have hyx : (y : ℝ) ≤ x := (le_self_pow₀ hy1 (by omega)).trans hykR
  have hlogy : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hyx
  have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  rcases eq_or_lt_of_le hk with rfl | hk3
  · -- squares
    have h := sum_divisors_sq_sub_sq_le y
    have hd := sum_card_divisors_le (2 * y)
    have hlog2y : Real.log ((2 * y : ℕ) : ℝ) ≤ 1 + Real.log x := by
      push_cast
      rw [Real.log_mul (by norm_num) (by positivity)]
      have := Real.log_two_lt_d9
      linarith
    have hd' : ((∑ u ∈ Icc 1 (2 * y), #u.divisors : ℕ) : ℝ) ≤ 2 * y * ℓ := by
      refine hd.trans ?_
      push_cast
      have : (0 : ℝ) ≤ 2 * y := by positivity
      push_cast at hlog2y
      nlinarith
    calc ((∑ p ∈ Icc 1 y ×ˢ Icc 1 y, #(p.2 ^ 2 - p.1 ^ 2).divisors : ℕ) : ℝ)
        ≤ ((∑ u ∈ Icc 1 (2 * y), #u.divisors : ℕ) : ℝ) ^ 2 := by exact_mod_cast h
      _ ≤ (2 * y * ℓ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd' 2
      _ = 4 * (y : ℝ) ^ 2 * ℓ ^ 2 := by ring
      _ ≤ 4 * x * ℓ ^ 2 := by gcongr
  · -- higher powers
    have h := sum_divisors_pow_sub_pow_le (k := k) (by omega) y
    have hd := sum_card_divisors_le y
    have hkR : (k : ℝ) ≤ 2 * Real.log x :=
      (Nat.cast_le.2 hkL).trans (natLog_le hx1 hx)
    have hpow : (y : ℝ) ^ (k - 1) * y = (y : ℝ) ^ k := by
      rw [← pow_succ]; congr 1; omega
    calc ((∑ p ∈ Icc 1 y ×ˢ Icc 1 y, #(p.2 ^ k - p.1 ^ k).divisors : ℕ) : ℝ)
        ≤ ((2 * k * y ^ (k - 1) * ∑ u ∈ Icc 1 y, #u.divisors : ℕ) : ℝ) := by exact_mod_cast h
      _ = 2 * k * (y : ℝ) ^ (k - 1) * ((∑ u ∈ Icc 1 y, #u.divisors : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 2 * k * (y : ℝ) ^ (k - 1) * (y * (1 + Real.log y)) := by gcongr
      _ = 2 * k * ((y : ℝ) ^ (k - 1) * y) * (1 + Real.log y) := by ring
      _ ≤ 2 * (2 * Real.log x) * x * ℓ := by
          rw [hpow]
          have : 1 + Real.log y ≤ ℓ := by rw [hℓ]; linarith
          gcongr
      _ ≤ 4 * x * ℓ ^ 2 := by
          have : Real.log x ≤ ℓ := by rw [hℓ]; linarith
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x) (by linarith : (0 : ℝ) ≤ ℓ)]

/-- **Proper prime powers in residue classes, on average.** For any choice of a class `a q` mod
each `q`, `∑_{q ≤ Q} (ψ(x; q, a_q) − ϑ(x; q, a_q)) ≤ 2 ℓ² (Q (T + 1) + 8 x ℓ² / T)` with
`ℓ = 2 + log x`. -/
theorem sum_psiMod_sub_thetaMod_le {x : ℝ} (hx : 1 ≤ x) (Q : ℕ) (a : ∀ q : ℕ, ZMod q) {T : ℝ}
    (hT : 0 < T) :
    ∑ q ∈ Icc 1 Q, (psiMod x q (a q) - thetaMod x q (a q)) ≤
      2 * (2 + Real.log x) ^ 2 * (Q * (T + 1) + 8 * x * (2 + Real.log x) ^ 2 / T) := by
  set X := ⌊x⌋₊ with hX
  have hXx : (X : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  set ℓ := 2 + Real.log x with hℓ
  set R : ℝ := Q * (T + 1) + 8 * x * ℓ ^ 2 / T with hR
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  set c : ℕ → ℕ → ℕ := fun k q ↦ #{m ∈ Icc 1 (kroot k X) | ((m ^ k : ℕ) : ZMod q) = a q} with hc
  have hk : ∀ k ∈ Icc 2 (Nat.log 2 X), ∑ q ∈ Icc 1 Q, (c k q : ℝ) ≤ R := by
    intro k hk
    rw [mem_Icc] at hk
    have h := sum_card_classes_le (M := Icc 1 (kroot k X)) (f := fun m ↦ m ^ k)
      (fun m _ m' _ h ↦ Nat.pow_left_injective (by omega) h) Q a hT
    beta_reduce at h
    refine h.trans ?_
    rw [hR]
    have hp := pairSum_le hk.1 hk.2 hXx
    have : 2 * ((∑ p ∈ Icc 1 (kroot k X) ×ˢ Icc 1 (kroot k X),
        #(p.2 ^ k - p.1 ^ k).divisors : ℕ) : ℝ) / T ≤ 8 * x * ℓ ^ 2 / T := by
      rw [div_le_div_iff_of_pos_right hT]; linarith
    linarith
  have hcount : ∑ q ∈ Icc 1 Q, (#(properPowers X q (a q)) : ℝ) ≤ 2 * ℓ * R := by
    calc ∑ q ∈ Icc 1 Q, (#(properPowers X q (a q)) : ℝ)
        ≤ ∑ q ∈ Icc 1 Q, ∑ k ∈ Icc 2 (Nat.log 2 X), (c k q : ℝ) :=
          sum_le_sum fun q _ ↦ by exact_mod_cast card_properPowers_le X q (a q)
      _ = ∑ k ∈ Icc 2 (Nat.log 2 X), ∑ q ∈ Icc 1 Q, (c k q : ℝ) := sum_comm
      _ ≤ ∑ _k ∈ Icc 2 (Nat.log 2 X), R := sum_le_sum hk
      _ = #(Icc 2 (Nat.log 2 X)) * R := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * ℓ * R := by
          refine mul_le_mul_of_nonneg_right ?_ hR0
          have h1 : (#(Icc 2 (Nat.log 2 X)) : ℝ) ≤ Nat.log 2 X := by
            rw [Nat.card_Icc]; exact_mod_cast (by omega : Nat.log 2 X + 1 - 2 ≤ Nat.log 2 X)
          have h2 := natLog_le hx hXx
          rw [hℓ]; linarith
  calc ∑ q ∈ Icc 1 Q, (psiMod x q (a q) - thetaMod x q (a q))
      ≤ ∑ q ∈ Icc 1 Q, Real.log x * #(properPowers X q (a q)) :=
        sum_le_sum fun q _ ↦ psiMod_sub_thetaMod_le hx q (a q)
    _ = Real.log x * ∑ q ∈ Icc 1 Q, (#(properPowers X q (a q)) : ℝ) := by rw [mul_sum]
    _ ≤ ℓ * (2 * ℓ * R) :=
        mul_le_mul (by rw [hℓ]; linarith) hcount (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          (by rw [hℓ]; linarith)
    _ = 2 * ℓ ^ 2 * R := by ring

/-! ### Comparing `E_ψ` and `E_ϑ` -/

/-- For `q ≥ 1` there is a class `a` with
`|E_ψ(x; q) − E_ϑ(x; q)| ≤ (ψ(x; q, a) − ϑ(x; q, a)) + (ψ(x) − ϑ(x)) / φ(q)`. -/
theorem exists_abs_EPsi_sub_ETheta_le (x : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ a : ZMod q, |EPsi x q - ETheta x q| ≤
      (psiMod x q a - thetaMod x q a) +
        (Chebyshev.psi x - Chebyshev.theta x) / (q.totient : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨u₀, hu₀⟩ := Finite.exists_max
    (fun u : (ZMod q)ˣ ↦ psiMod x q u - thetaMod x q u)
  refine ⟨u₀, ?_⟩
  set B : ℝ := (psiMod x q u₀ - thetaMod x q u₀) +
    (Chebyshev.psi x - Chebyshev.theta x) / (q.totient : ℝ) with hB
  set F : (ZMod q)ˣ → ℝ := fun u ↦ |psiMod x q u - Chebyshev.psi x / (q.totient : ℝ)| with hF
  set G : (ZMod q)ˣ → ℝ := fun u ↦ |thetaMod x q u - Chebyshev.theta x / (q.totient : ℝ)|
    with hG
  have hmain : ∀ u, |F u - G u| ≤ B := by
    intro u
    have h1 := psiMod_sub_thetaMod_nonneg x q u
    have h2 : 0 ≤ (Chebyshev.psi x - Chebyshev.theta x) / (q.totient : ℝ) :=
      div_nonneg (sub_nonneg.2 (Chebyshev.theta_le_psi x)) (Nat.cast_nonneg _)
    calc |F u - G u| ≤ |(psiMod x q u - Chebyshev.psi x / (q.totient : ℝ)) -
          (thetaMod x q u - Chebyshev.theta x / (q.totient : ℝ))| := abs_abs_sub_abs_le _ _
      _ = |(psiMod x q u - thetaMod x q u) -
          (Chebyshev.psi x - Chebyshev.theta x) / (q.totient : ℝ)| := by
          congr 1; ring
      _ ≤ |psiMod x q u - thetaMod x q u| +
          |(Chebyshev.psi x - Chebyshev.theta x) / (q.totient : ℝ)| := abs_sub _ _
      _ = (psiMod x q u - thetaMod x q u) +
          (Chebyshev.psi x - Chebyshev.theta x) / (q.totient : ℝ) := by
          rw [abs_of_nonneg h1, abs_of_nonneg h2]
      _ ≤ B := by rw [hB]; linarith [hu₀ u]
  have hFb : BddAbove (Set.range F) := (Set.finite_range F).bddAbove
  have hGb : BddAbove (Set.range G) := (Set.finite_range G).bddAbove
  have e1 : EPsi x q = ⨆ u, F u := rfl
  have e2 : ETheta x q = ⨆ u, G u := rfl
  rw [e1, e2, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun u ↦ ?_
    have := (abs_sub_le_iff.1 (hmain u)).1
    linarith [le_ciSup hGb u]
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun u ↦ ?_
    have := (abs_sub_le_iff.1 (hmain u)).2
    linarith [le_ciSup hFb u]

/-- The averaged comparison: for `x ≥ 1`, `Q ≥ 0` and `T > 0`, with `ℓ = 2 + log x`,
`∑_{q ≤ Q} |E_ψ − E_ϑ| ≤ 2 ℓ² (Q (T + 1) + 8 x ℓ² / T) + 2 √x log x (log₂ Q + 1)(1 + log Q)`. -/
theorem sum_abs_EPsi_sub_ETheta_le {x : ℝ} (hx : 1 ≤ x) (Q : ℕ) {T : ℝ} (hT : 0 < T) :
    ∑ q ∈ Icc 1 Q, |EPsi x q - ETheta x q| ≤
      2 * (2 + Real.log x) ^ 2 * (Q * (T + 1) + 8 * x * (2 + Real.log x) ^ 2 / T) +
        2 * √x * Real.log x * (((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q)) := by
  have hex : ∀ q : ℕ, ∃ a : ZMod q, 1 ≤ q → |EPsi x q - ETheta x q| ≤
      (psiMod x q a - thetaMod x q a) +
        (Chebyshev.psi x - Chebyshev.theta x) / (q.totient : ℝ) := by
    intro q
    by_cases hq : 1 ≤ q
    · obtain ⟨a, ha⟩ := exists_abs_EPsi_sub_ETheta_le x hq
      exact ⟨a, fun _ ↦ ha⟩
    · exact ⟨0, fun h ↦ absurd h hq⟩
  choose a ha using hex
  have hψθ : 0 ≤ Chebyshev.psi x - Chebyshev.theta x := sub_nonneg.2 (Chebyshev.theta_le_psi x)
  calc ∑ q ∈ Icc 1 Q, |EPsi x q - ETheta x q|
      ≤ ∑ q ∈ Icc 1 Q, ((psiMod x q (a q) - thetaMod x q (a q)) +
          (Chebyshev.psi x - Chebyshev.theta x) * ((q.totient : ℝ))⁻¹) :=
        sum_le_sum fun q hq ↦ by
          rw [← div_eq_mul_inv]; exact ha q (mem_Icc.1 hq).1
    _ = ∑ q ∈ Icc 1 Q, (psiMod x q (a q) - thetaMod x q (a q)) +
          (Chebyshev.psi x - Chebyshev.theta x) * ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ _ := by
        refine add_le_add (sum_psiMod_sub_thetaMod_le hx Q a hT) ?_
        exact mul_le_mul (Chebyshev.psi_sub_theta_le hx) (sum_inv_totient_le Q)
          (sum_nonneg fun _ _ ↦ by positivity)
          (by have := Real.log_nonneg hx; positivity)

/-! ### The asymptotic form -/

/-- Powers of `2 + log x` are dominated by any positive power of `x`. -/
theorem exists_polylog_le_rpow {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∃ K > (0 : ℝ), ∀ x : ℝ, 1 ≤ x → (2 + Real.log x) ^ B ≤ K * x ^ δ := by
  set ε := δ / B with hε
  have hεpos : 0 < ε := div_pos hδ hB
  refine ⟨(2 + 1 / ε) ^ B, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have h1 : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx0.le hεpos
  have h2 : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow hx hεpos.le
  have h3 : 2 + Real.log x ≤ (2 + 1 / ε) * x ^ ε := by
    have : x ^ ε / ε = (1 / ε) * x ^ ε := by ring
    nlinarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  calc (2 + Real.log x) ^ B ≤ ((2 + 1 / ε) * x ^ ε) ^ B :=
        Real.rpow_le_rpow (by linarith) h3 hB.le
    _ = (2 + 1 / ε) ^ B * x ^ δ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le]
        congr 2
        rw [hε]; field_simp

/-- For `θ < 1` the two error sums differ by `O(x / (log x)^A)` for every `A`. -/
theorem sum_abs_EPsi_sub_ETheta_isSmall {θ : ℝ} (hθ : θ < 1) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
      ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, |EPsi x q - ETheta x q| ≤ C * x / Real.log x ^ A := by
  set θ' : ℝ := max θ (1 / 2) with hθ'
  have hθ'1 : θ' < 1 := max_lt hθ (by norm_num)
  have hθ'half : 1 / 2 ≤ θ' := le_max_right _ _
  set δ : ℝ := 1 - θ' with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  obtain ⟨K, hK, hKb⟩ := exists_polylog_le_rpow (B := 2 * A + 6) (by linarith) hδpos
  refine ⟨8 * K + 16, by positivity, fun x hx ↦ ?_⟩
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  set ℓ : ℝ := 2 + Real.log x with hℓ
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ]; linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hlogℓ : Real.log x ≤ ℓ := by rw [hℓ]; linarith
  set Q : ℕ := ⌊x ^ θ⌋₊ with hQ
  set T : ℝ := ℓ ^ (A + 4) with hTdef
  have hT1 : 1 ≤ T := Real.one_le_rpow hℓ1 (by linarith)
  have hT0 : 0 < T := by linarith
  -- size of `Q`
  have hQθ : (Q : ℝ) ≤ x ^ θ' :=
    (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _))
  have hxθ'x : x ^ θ' ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 hθ'1.le
  have hQx : (Q : ℝ) ≤ x := hQθ.trans hxθ'x
  have hlogQ : Real.log Q ≤ Real.log x := by
    rcases Nat.eq_zero_or_pos Q with h0 | hpos
    · rw [h0]; simpa using hlogpos.le
    · exact Real.log_le_log (by exact_mod_cast hpos) hQx
  have hlog2Q : (Nat.log 2 Q : ℝ) ≤ 2 * Real.log x := natLog_le hx1 hQx
  -- the key power estimate: `ℓ^(A+6) x^θ' ≤ K x / ℓ^A`
  have hkey : ℓ ^ (A + 6) * x ^ θ' ≤ K * x / ℓ ^ A := by
    have h := hKb x hx1
    have e1 : ℓ ^ (2 * A + 6) = ℓ ^ (A + 6) * ℓ ^ A := by
      rw [← Real.rpow_add hℓ0]; congr 1; ring
    have e2 : x ^ δ * x ^ θ' = x := by
      rw [← Real.rpow_add hx0, hδ]; simp
    rw [e1] at h
    rw [le_div_iff₀ (by positivity)]
    calc ℓ ^ (A + 6) * x ^ θ' * ℓ ^ A = ℓ ^ (A + 6) * ℓ ^ A * x ^ θ' := by ring
      _ ≤ K * x ^ δ * x ^ θ' := mul_le_mul_of_nonneg_right h (by positivity)
      _ = K * x := by rw [mul_assoc, e2]
  have hℓA : x / ℓ ^ A ≤ x / Real.log x ^ A :=
    div_le_div_of_nonneg_left hx0.le (by positivity)
      (Real.rpow_le_rpow hlogpos.le hlogℓ hA.le)
  have hxℓA : 0 ≤ x / ℓ ^ A := by positivity
  have hb := sum_abs_EPsi_sub_ETheta_le hx1 Q hT0
  rw [← hℓ] at hb
  -- the three pieces
  have hℓ2 : ℓ ^ (2 : ℕ) = ℓ ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
  have hℓ3 : ℓ ^ (3 : ℕ) = ℓ ^ (3 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
  have p1 : 2 * ℓ ^ 2 * (Q * (T + 1)) ≤ 4 * (ℓ ^ (A + 6) * x ^ θ') := by
    have hT2 : T + 1 ≤ 2 * T := by linarith
    have e : ℓ ^ (2 : ℕ) * T = ℓ ^ (A + 6) := by
      rw [hℓ2, hTdef, ← Real.rpow_add hℓ0]; congr 1; ring
    calc 2 * ℓ ^ 2 * (Q * (T + 1)) ≤ 2 * ℓ ^ 2 * (x ^ θ' * (2 * T)) := by gcongr
      _ = 4 * (ℓ ^ (2 : ℕ) * T * x ^ θ') := by ring
      _ = 4 * (ℓ ^ (A + 6) * x ^ θ') := by rw [e]
  have p2 : 2 * ℓ ^ 2 * (8 * x * ℓ ^ 2 / T) = 16 * (x / ℓ ^ A) := by
    have e : ℓ ^ (2 : ℕ) * ℓ ^ (2 : ℕ) * ℓ ^ A = T := by
      rw [hℓ2, hTdef, ← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0]; congr 1; ring
    have hℓApos : 0 < ℓ ^ A := by positivity
    rw [← e]
    field_simp
    ring
  have p3 : 2 * √x * Real.log x * (((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q)) ≤
      4 * (ℓ ^ (A + 6) * x ^ θ') := by
    have hs : √x ≤ x ^ θ' := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx1 hθ'half
    have h1 : (Nat.log 2 Q : ℝ) + 1 ≤ 2 * ℓ := by rw [hℓ]; linarith
    have h2 : 1 + Real.log Q ≤ ℓ := by rw [hℓ]; linarith
    have h3 : ℓ ^ (3 : ℕ) ≤ ℓ ^ (A + 6) := by
      rw [hℓ3]; exact Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
    have hlogQ0 : 0 ≤ 1 + Real.log Q := by
      have : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
      linarith
    calc 2 * √x * Real.log x * (((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q))
        ≤ 2 * x ^ θ' * ℓ * ((2 * ℓ) * ℓ) := by gcongr
      _ = 4 * (ℓ ^ (3 : ℕ) * x ^ θ') := by ring
      _ ≤ 4 * (ℓ ^ (A + 6) * x ^ θ') := by gcongr
  calc ∑ q ∈ Icc 1 Q, |EPsi x q - ETheta x q|
      ≤ 2 * ℓ ^ 2 * (Q * (T + 1) + 8 * x * ℓ ^ 2 / T) +
        2 * √x * Real.log x * (((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q)) := hb
    _ = 2 * ℓ ^ 2 * (Q * (T + 1)) + 2 * ℓ ^ 2 * (8 * x * ℓ ^ 2 / T) +
        2 * √x * Real.log x * (((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q)) := by ring
    _ ≤ 4 * (K * x / ℓ ^ A) + 16 * (x / ℓ ^ A) + 4 * (K * x / ℓ ^ A) := by
        rw [p2]; linarith
    _ = (8 * K + 16) * (x / ℓ ^ A) := by ring
    _ ≤ (8 * K + 16) * (x / Real.log x ^ A) :=
        mul_le_mul_of_nonneg_left hℓA (by positivity)
    _ = (8 * K + 16) * x / Real.log x ^ A := by ring

/-- **The `ψ` and `ϑ` forms of `EH(θ)` are equivalent**, for every `θ < 1`. -/
theorem ehLevelPsi_iff_ehLevelTheta {θ : ℝ} (hθ : θ < 1) : EHLevelPsi θ ↔ EHLevelTheta θ := by
  constructor
  · intro h A hA
    obtain ⟨C₁, hC₁, h₁⟩ := h A hA
    obtain ⟨C₂, hC₂, h₂⟩ := sum_abs_EPsi_sub_ETheta_isSmall hθ hA
    refine ⟨C₁ + C₂, by positivity, fun x hx ↦ ?_⟩
    calc ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, ETheta x q
        ≤ ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, (EPsi x q + |EPsi x q - ETheta x q|) :=
          sum_le_sum fun q _ ↦ by linarith [neg_abs_le (EPsi x q - ETheta x q)]
      _ = ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPsi x q + ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, |EPsi x q - ETheta x q| :=
          sum_add_distrib
      _ ≤ C₁ * x / Real.log x ^ A + C₂ * x / Real.log x ^ A := add_le_add (h₁ x hx) (h₂ x hx)
      _ = (C₁ + C₂) * x / Real.log x ^ A := by ring
  · intro h A hA
    obtain ⟨C₁, hC₁, h₁⟩ := h A hA
    obtain ⟨C₂, hC₂, h₂⟩ := sum_abs_EPsi_sub_ETheta_isSmall hθ hA
    refine ⟨C₁ + C₂, by positivity, fun x hx ↦ ?_⟩
    calc ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, EPsi x q
        ≤ ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, (ETheta x q + |EPsi x q - ETheta x q|) :=
          sum_le_sum fun q _ ↦ by linarith [le_abs_self (EPsi x q - ETheta x q)]
      _ = ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, ETheta x q + ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, |EPsi x q - ETheta x q| :=
          sum_add_distrib
      _ ≤ C₁ * x / Real.log x ^ A + C₂ * x / Real.log x ^ A := add_le_add (h₁ x hx) (h₂ x hx)
      _ = (C₁ + C₂) * x / Real.log x ^ A := by ring

/-- The conjecture in the `ψ` form is equivalent to the conjecture in the `ϑ` form. -/
theorem elliottHalberstamConjecturePsi_iff_theta :
    ElliottHalberstamConjecturePsi ↔ ElliottHalberstamConjectureTheta :=
  forall₂_congr fun _ hθ ↦ ehLevelPsi_iff_ehLevelTheta hθ

end ElliottHalberstam
