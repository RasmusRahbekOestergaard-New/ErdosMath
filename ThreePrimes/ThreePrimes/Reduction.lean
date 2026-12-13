/-
From the weighted count `R(N)` to sums of three primes.
-/
import ThreePrimes.CircleMethod

/-!
# Removing prime powers

`R(N)` counts representations `N = a + b + c` weighted by `Λ(a) Λ(b) Λ(c)`, so prime powers
`p^k` with `k ≥ 2` also contribute.  There are at most `√N log₂ N` of them up to `N`
(`card_primePow_not_prime_le`), so they contribute `O(N^{3/2} (log N)^4)`
(`R_le_of_no_prime_triple`).  Hence a lower bound `R(N) ≥ c N²` for large odd `N` gives the
three-primes theorem (`threePrimes_of_R_lower`).
-/

open Finset ArithmeticFunction Filter Asymptotics

namespace ThreePrimes

/-- **Vinogradov's three-primes theorem**: every sufficiently large odd number is a sum of
three primes. -/
def ThreePrimesStatement : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, Odd N → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = N

/-- A prime power that is not prime. -/
def ProperPrimePow (n : ℕ) : Prop := IsPrimePow n ∧ ¬ n.Prime

instance : DecidablePred ProperPrimePow := fun n ↦ by unfold ProperPrimePow; infer_instance

/-- At most `√N · log₂ N` prime powers `p^k ≤ N` with `k ≥ 2`. -/
theorem card_properPrimePow_le (N : ℕ) :
    ((Icc 1 N).filter ProperPrimePow).card ≤ Nat.sqrt N * Nat.log 2 N := by
  have hsub : (Icc 1 N).filter ProperPrimePow ⊆
      (Icc 1 (Nat.sqrt N) ×ˢ Icc 2 (Nat.log 2 N)).image (fun x ↦ x.1 ^ x.2) := by
    intro a ha
    simp only [mem_filter, mem_Icc, ProperPrimePow] at ha
    obtain ⟨⟨_, haN⟩, hpp, hnp⟩ := ha
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · exfalso
        have : k = 1 := by omega
        subst this
        exact hnp (by simpa using hp)
      · exact h
    have hp2 : 2 ≤ p := hp.two_le
    simp only [mem_image, mem_product, mem_Icc, Prod.exists]
    refine ⟨p, k, ⟨⟨hp.one_le, ?_⟩, hk2, ?_⟩, rfl⟩
    · rw [Nat.le_sqrt]
      calc p * p = p ^ 2 := by ring
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ ≤ N := haN
    · apply Nat.le_log_of_pow_le (by norm_num)
      calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
        _ ≤ N := haN
  calc ((Icc 1 N).filter ProperPrimePow).card
      ≤ ((Icc 1 (Nat.sqrt N) ×ˢ Icc 2 (Nat.log 2 N)).image (fun x ↦ x.1 ^ x.2)).card :=
        card_le_card hsub
    _ ≤ (Icc 1 (Nat.sqrt N) ×ˢ Icc 2 (Nat.log 2 N)).card := card_image_le
    _ = Nat.sqrt N * (Nat.log 2 N + 1 - 2) := by simp
    _ ≤ Nat.sqrt N * Nat.log 2 N := Nat.mul_le_mul_left _ (by omega)

/-- Triples `a + b + c = N` whose first entry satisfies `P`: at most `#P · N`. -/
theorem sum_triple_first_le (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
      (if a + b + c = N ∧ P a then (1 : ℝ) else 0) ≤ ((Icc 1 N).filter P).card * N := by
  have hc : ∀ a b, ∑ c ∈ Icc 1 N, (if a + b + c = N ∧ P a then (1 : ℝ) else 0) ≤
      if P a then 1 else 0 := by
    intro a b
    rw [sum_boole]
    split_ifs with hP
    · norm_cast
      apply card_le_one.2
      intro x hx y hy
      simp only [mem_filter] at hx hy
      omega
    · simp [hP]
  calc ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
        (if a + b + c = N ∧ P a then (1 : ℝ) else 0)
      ≤ ∑ a ∈ Icc 1 N, ∑ _b ∈ Icc 1 N, (if P a then (1 : ℝ) else 0) :=
        sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ hc a b
    _ = ((Icc 1 N).filter P).card * N := by
        simp only [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
        rw [← mul_sum, sum_boole]
        ring

theorem vonMangoldt_le_log_of_le {n N : ℕ} (hn : n ≤ N) : Λ n ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp only [ArithmeticFunction.map_zero]
    exact Real.log_natCast_nonneg N
  · exact vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hn))

/-- If `N` is not a sum of three primes, only proper prime powers contribute to `R(N)`. -/
theorem R_le_of_no_prime_triple (N : ℕ)
    (h : ¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = N) :
    R N ≤ 3 * ((Nat.sqrt N * Nat.log 2 N : ℕ) * N) * Real.log N ^ 3 := by
  set L := Real.log N
  have hL : 0 ≤ L := Real.log_natCast_nonneg N
  set P := ProperPrimePow
  -- pointwise bound
  have hpt : ∀ a ∈ Icc 1 N, ∀ b ∈ Icc 1 N, ∀ c ∈ Icc 1 N,
      (if a + b + c = N then Λ a * Λ b * Λ c else 0) ≤
        L ^ 3 * ((if a + b + c = N ∧ P a then (1 : ℝ) else 0) +
          (if b + a + c = N ∧ P b then (1 : ℝ) else 0) +
          (if c + a + b = N ∧ P c then (1 : ℝ) else 0)) := by
    intro a ha b hb c hc
    simp only [mem_Icc] at ha hb hc
    have hnn : 0 ≤ (if a + b + c = N ∧ P a then (1 : ℝ) else 0) +
        (if b + a + c = N ∧ P b then (1 : ℝ) else 0) +
        (if c + a + b = N ∧ P c then (1 : ℝ) else 0) := by
      positivity
    by_cases hs : a + b + c = N
    · rw [if_pos hs]
      by_cases hz : Λ a = 0 ∨ Λ b = 0 ∨ Λ c = 0
      · have : Λ a * Λ b * Λ c = 0 := by
          rcases hz with h | h | h <;> simp [h]
        rw [this]
        positivity
      · push Not at hz
        obtain ⟨hza, hzb, hzc⟩ := hz
        have hpa := vonMangoldt_ne_zero_iff.1 hza
        have hpb := vonMangoldt_ne_zero_iff.1 hzb
        have hpc := vonMangoldt_ne_zero_iff.1 hzc
        have hone : 1 ≤ (if a + b + c = N ∧ P a then (1 : ℝ) else 0) +
            (if b + a + c = N ∧ P b then (1 : ℝ) else 0) +
            (if c + a + b = N ∧ P c then (1 : ℝ) else 0) := by
          by_cases hA : P a
          · have e1 : (if a + b + c = N ∧ P a then (1 : ℝ) else 0) = 1 := if_pos ⟨hs, hA⟩
            have : 0 ≤ (if b + a + c = N ∧ P b then (1 : ℝ) else 0) := by positivity
            have : 0 ≤ (if c + a + b = N ∧ P c then (1 : ℝ) else 0) := by positivity
            linarith
          by_cases hB : P b
          · have e1 : (if b + a + c = N ∧ P b then (1 : ℝ) else 0) = 1 :=
              if_pos ⟨by omega, hB⟩
            have : 0 ≤ (if a + b + c = N ∧ P a then (1 : ℝ) else 0) := by positivity
            have : 0 ≤ (if c + a + b = N ∧ P c then (1 : ℝ) else 0) := by positivity
            linarith
          by_cases hC : P c
          · have e1 : (if c + a + b = N ∧ P c then (1 : ℝ) else 0) = 1 :=
              if_pos ⟨by omega, hC⟩
            have : 0 ≤ (if a + b + c = N ∧ P a then (1 : ℝ) else 0) := by positivity
            have : 0 ≤ (if b + a + c = N ∧ P b then (1 : ℝ) else 0) := by positivity
            linarith
          exfalso
          simp only [P, ProperPrimePow, not_and, not_not] at hA hB hC
          exact h ⟨a, b, c, hA hpa, hB hpb, hC hpc, hs⟩
        have h1 : Λ a ≤ L := vonMangoldt_le_log_of_le ha.2
        have h2 : Λ b ≤ L := vonMangoldt_le_log_of_le hb.2
        have h3 : Λ c ≤ L := vonMangoldt_le_log_of_le hc.2
        have h0a := (vonMangoldt_nonneg : 0 ≤ Λ a)
        have h0b := (vonMangoldt_nonneg : 0 ≤ Λ b)
        have h0c := (vonMangoldt_nonneg : 0 ≤ Λ c)
        calc Λ a * Λ b * Λ c ≤ L * L * L := by
              apply mul_le_mul (mul_le_mul h1 h2 h0b hL) h3 h0c (mul_nonneg hL hL)
          _ = L ^ 3 * 1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hone (by positivity)
    · rw [if_neg hs]
      positivity
  have hA := sum_triple_first_le N P
  -- the second and third families, after reordering the sums
  have hB : ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
      (if b + a + c = N ∧ P b then (1 : ℝ) else 0) ≤ ((Icc 1 N).filter P).card * N := by
    rw [sum_comm]
    exact sum_triple_first_le N P
  have hC : ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
      (if c + a + b = N ∧ P c then (1 : ℝ) else 0) ≤ ((Icc 1 N).filter P).card * N := by
    simp_rw [sum_comm (s := Icc 1 N) (t := Icc 1 N)
      (f := fun b c ↦ if c + _ + b = N ∧ P c then (1 : ℝ) else 0)]
    rw [sum_comm]
    exact sum_triple_first_le N P
  have hcard : (((Icc 1 N).filter P).card : ℝ) ≤ (Nat.sqrt N * Nat.log 2 N : ℕ) := by
    exact_mod_cast card_properPrimePow_le N
  calc R N ≤ ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
        L ^ 3 * ((if a + b + c = N ∧ P a then (1 : ℝ) else 0) +
          (if b + a + c = N ∧ P b then (1 : ℝ) else 0) +
          (if c + a + b = N ∧ P c then (1 : ℝ) else 0)) :=
        sum_le_sum fun a ha ↦ sum_le_sum fun b hb ↦ sum_le_sum fun c hc ↦ hpt a ha b hb c hc
    _ = L ^ 3 * ((∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
            (if a + b + c = N ∧ P a then (1 : ℝ) else 0)) +
          (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
            (if b + a + c = N ∧ P b then (1 : ℝ) else 0)) +
          (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
            (if c + a + b = N ∧ P c then (1 : ℝ) else 0))) := by
        simp only [mul_sum, ← sum_add_distrib, mul_add]
    _ ≤ L ^ 3 * (3 * (((Icc 1 N).filter P).card * N)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ ≤ L ^ 3 * (3 * ((Nat.sqrt N * Nat.log 2 N : ℕ) * N)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : (0 : ℝ) ≤ N := by positivity
        nlinarith
    _ = _ := by ring

/-- `Nat.sqrt N ≤ √N`. -/
theorem natSqrt_le_sqrt (N : ℕ) : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := by
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast Nat.sqrt_le' N

/-- `log₂ N ≤ 2 log N`. -/
theorem natLog_two_le (N : ℕ) : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h1 : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have h2 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h1
  have h3 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h4 : (0 : ℝ) ≤ Nat.log 2 N := by positivity
  nlinarith

/-- `6 (log N)^4 ≤ ε √N` for all large `N`. -/
theorem eventually_log_pow_le_sqrt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 6 * Real.log N ^ 4 ≤ ε * Real.sqrt N := by
  have ho := isLittleO_log_rpow_rpow_atTop (r := (4 : ℝ)) (s := (1 / 2 : ℝ)) (by norm_num)
  have hb := ho.def (c := ε / 6) (by positivity)
  have hb' := tendsto_natCast_atTop_atTop.eventually hb
  filter_upwards [hb', eventually_ge_atTop 1] with N hN hN1
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN0
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hN
  rw [show Real.log N ^ (4 : ℝ) = Real.log N ^ (4 : ℕ) by norm_cast,
    ← Real.sqrt_eq_rpow] at hN
  linarith

/-- **Reduction**: a lower bound `R(N) ≥ c N²` for large odd `N` implies the three-primes
theorem. -/
theorem threePrimes_of_R_lower
    (h : ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, Odd N → c * (N : ℝ) ^ 2 ≤ R N) :
    ThreePrimesStatement := by
  obtain ⟨c, hc, N₀, hN₀⟩ := h
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((eventually_log_pow_le_sqrt (ε := c / 2) (by positivity)).and (eventually_ge_atTop 1))
  refine ⟨max N₀ N₁, fun N hN hodd ↦ ?_⟩
  by_contra hno
  obtain ⟨hlog, hN1⟩ := hN₁ N (le_of_max_le_right hN)
  have hR := hN₀ N (le_of_max_le_left hN) hodd
  have hle := R_le_of_no_prime_triple N hno
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hL : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hs := natSqrt_le_sqrt N
  have hl := natLog_two_le N
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
  have hsqrt0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  push_cast at hle
  -- R(N) ≤ 3 √N (2 log N) N (log N)^3 = 6 (log N)^4 · √N · N ≤ (c/2) N²
  have h1 : (Nat.sqrt N : ℝ) * Nat.log 2 N ≤ Real.sqrt N * (2 * Real.log N) :=
    mul_le_mul hs hl (by positivity) hsqrt0
  have h2 : R N ≤ 3 * (Real.sqrt N * (2 * Real.log N) * N) * Real.log N ^ 3 := by
    refine hle.trans ?_
    gcongr
  have h3 : 3 * (Real.sqrt N * (2 * Real.log N) * N) * Real.log N ^ 3 =
      (6 * Real.log N ^ 4) * (Real.sqrt N * N) := by ring
  have h4 : (6 * Real.log N ^ 4) * (Real.sqrt N * N) ≤ (c / 2 * Real.sqrt N) * (Real.sqrt N * N) :=
    mul_le_mul_of_nonneg_right hlog (by positivity)
  have h5 : (c / 2 * Real.sqrt N) * (Real.sqrt N * N) = c / 2 * N ^ 2 := by
    rw [show (c / 2 * Real.sqrt N) * (Real.sqrt N * N) = c / 2 * (Real.sqrt N * Real.sqrt N) * N
      by ring, hsq]
    ring
  have : c * (N : ℝ) ^ 2 ≤ c / 2 * N ^ 2 := by linarith
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  nlinarith [mul_pos hc hN2]

end ThreePrimes
