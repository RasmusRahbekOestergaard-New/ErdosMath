import ElliottHalberstam.DivisorBounds

/-!
# `k`-th powers in residue classes, on average over the modulus

For the comparison of `ψ(x; q, a)` with `ϑ(x; q, a)` we must bound, on average over `q ≤ Q`, the
number of `k`-th powers `m^k` (`m ≤ y`) in a single residue class mod `q`. The trivial bound
`y` per modulus is too weak when `Q` is large. We use a pair-counting argument instead: if a class
mod `q` contains `c` of the `m^k`, then `q` divides `c(c - 1)` of the differences
`m'^k - m^k`, and `c ≤ T + 1 + c(c-1)/T` for every `T > 0`. Summing over `q`,
`∑_{q ≤ Q} c_q ≤ Q (T + 1) + (2/T) ∑_{m < m'} d(m'^k - m^k)` (`sum_card_classes_le`), and the
divisor sum is bounded using the factor `m' - m` of `m'^k - m^k`
(`sum_divisors_sq_sub_sq_le`, `sum_divisors_pow_sub_pow_le`).
-/

open Finset

namespace ElliottHalberstam

theorem natCast_le_add_pairs (c : ℕ) {T : ℝ} (hT : 0 < T) :
    (c : ℝ) ≤ T + 1 + ((c * c - c : ℕ) : ℝ) / T := by
  have hnn : (0 : ℝ) ≤ ((c * c - c : ℕ) : ℝ) / T := by positivity
  rcases le_or_gt (c : ℝ) (T + 1) with h | h
  · linarith
  · have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | h0
      · norm_num at h; linarith
      · exact h0
    have e : ((c * c - c : ℕ) : ℝ) = c * ((c : ℝ) - 1) := by
      have : c * c - c = c * (c - 1) := by rw [Nat.mul_sub, mul_one]
      rw [this]; push_cast [Nat.cast_sub hc1]; ring
    rw [e]
    have : (c : ℝ) ≤ c * ((c : ℝ) - 1) / T := by
      rw [le_div_iff₀ hT]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg c)
    linarith

/-- The pair-counting bound: for `f` injective on `M` and any choice of a class `a q` for each
modulus, `∑_{q ≤ Q} #{m ∈ M : f m ≡ a_q (q)} ≤ Q (T + 1) + (2/T) ∑_{m, m' ∈ M} d(f m' - f m)`
(the differences are truncated, so only pairs with `f m < f m'` count). -/
theorem sum_card_classes_le {M : Finset ℕ} {f : ℕ → ℕ} (hf : Set.InjOn f M) (Q : ℕ)
    (a : ∀ q : ℕ, ZMod q) {T : ℝ} (hT : 0 < T) :
    ∑ q ∈ Icc 1 Q, (#{m ∈ M | ((f m : ℕ) : ZMod q) = a q} : ℝ) ≤
      Q * (T + 1) + 2 * ((∑ p ∈ M ×ˢ M, #(f p.2 - f p.1).divisors : ℕ) : ℝ) / T := by
  set c : ℕ → ℕ := fun q ↦ #{m ∈ M | ((f m : ℕ) : ZMod q) = a q} with hc
  set V : ℕ := ∑ p ∈ M ×ˢ M, #(f p.2 - f p.1).divisors with hV
  -- pairs in a class
  have hpairs : ∀ q, c q * c q - c q ≤
      #{p ∈ M.offDiag | ((f p.1 : ℕ) : ZMod q) = ((f p.2 : ℕ) : ZMod q)} := by
    intro q
    rw [hc, ← offDiag_card]
    refine card_le_card fun p hp ↦ ?_
    rw [mem_offDiag] at hp
    obtain ⟨h1, h2, hne⟩ := hp
    rw [mem_filter] at h1 h2
    exact mem_filter.2 ⟨mem_offDiag.2 ⟨h1.1, h2.1, hne⟩, h1.2.trans h2.2.symm⟩
  -- double counting
  have hdc : ∑ q ∈ Icc 1 Q, #{p ∈ M.offDiag | ((f p.1 : ℕ) : ZMod q) = ((f p.2 : ℕ) : ZMod q)}
      ≤ 2 * V := by
    calc ∑ q ∈ Icc 1 Q, #{p ∈ M.offDiag | ((f p.1 : ℕ) : ZMod q) = ((f p.2 : ℕ) : ZMod q)}
        = ∑ p ∈ M.offDiag, #{q ∈ Icc 1 Q | ((f p.1 : ℕ) : ZMod q) = ((f p.2 : ℕ) : ZMod q)} :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ ≤ ∑ p ∈ M.offDiag, (#(f p.2 - f p.1).divisors + #(f p.1 - f p.2).divisors) := by
          refine sum_le_sum fun p hp ↦ ?_
          rw [mem_offDiag] at hp
          have hne : f p.1 ≠ f p.2 := fun h ↦ hp.2.2 (hf hp.1 hp.2.1 h)
          refine (card_le_card fun q hq ↦ ?_).trans (card_union_le _ _)
          rw [mem_filter, ZMod.natCast_eq_natCast_iff] at hq
          rw [mem_union, Nat.mem_divisors, Nat.mem_divisors]
          rcases lt_or_gt_of_ne hne with h | h
          · exact Or.inl ⟨(Nat.modEq_iff_dvd' h.le).1 hq.2, by omega⟩
          · exact Or.inr ⟨(Nat.modEq_iff_dvd' h.le).1 hq.2.symm, by omega⟩
      _ ≤ ∑ p ∈ M ×ˢ M, (#(f p.2 - f p.1).divisors + #(f p.1 - f p.2).divisors) :=
          sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
            rw [mem_offDiag] at hp; exact mem_product.2 ⟨hp.1, hp.2.1⟩) fun _ _ _ ↦ Nat.zero_le _
      _ = 2 * V := by
          rw [sum_add_distrib, two_mul, hV]
          congr 1
          rw [sum_product, sum_product, sum_comm]
  have hsum : ∑ q ∈ Icc 1 Q, (c q * c q - c q) ≤ 2 * V :=
    (sum_le_sum fun q _ ↦ hpairs q).trans hdc
  calc ∑ q ∈ Icc 1 Q, (c q : ℝ)
      ≤ ∑ q ∈ Icc 1 Q, (T + 1 + ((c q * c q - c q : ℕ) : ℝ) / T) :=
        sum_le_sum fun q _ ↦ natCast_le_add_pairs (c q) hT
    _ = Q * (T + 1) + ((∑ q ∈ Icc 1 Q, (c q * c q - c q) : ℕ) : ℝ) / T := by
        rw [sum_add_distrib, sum_const, Nat.card_Icc, ← sum_div]
        push_cast
        simp
        ring
    _ ≤ Q * (T + 1) + 2 * (V : ℝ) / T := by
        gcongr
        exact_mod_cast hsum

/-- `(b + u)^k ≤ b^k + u k (b + u)^(k-1)`. -/
theorem add_pow_le_pow_add (b u k : ℕ) : (b + u) ^ k ≤ b ^ k + u * k * (b + u) ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have e : (b + u) ^ (k - 1) * (b + u) = (b + u) ^ k := by
      rw [← pow_succ]; congr 1; omega
    have hb : b ^ k ≤ (b + u) ^ k := Nat.pow_le_pow_left (by omega) k
    calc (b + u) ^ (k + 1) = (b + u) ^ k * (b + u) := pow_succ _ _
      _ ≤ (b ^ k + u * k * (b + u) ^ (k - 1)) * (b + u) := Nat.mul_le_mul_right _ ih
      _ = b ^ (k + 1) + u * b ^ k + u * k * ((b + u) ^ (k - 1) * (b + u)) := by ring
      _ ≤ b ^ (k + 1) + u * (b + u) ^ k + u * k * (b + u) ^ k := by
          rw [e]; gcongr
      _ = b ^ (k + 1) + u * (k + 1) * (b + u) ^ (k + 1 - 1) := by
          rw [Nat.add_sub_cancel]; ring

/-- Squares: `∑_{m < m' ≤ y} d(m'^2 - m^2) ≤ (∑_{u ≤ 2y} d(u))^2`. -/
theorem sum_divisors_sq_sub_sq_le (y : ℕ) :
    ∑ p ∈ Icc 1 y ×ˢ Icc 1 y, #(p.2 ^ 2 - p.1 ^ 2).divisors ≤
      (∑ u ∈ Icc 1 (2 * y), #u.divisors) ^ 2 := by
  set F := {p ∈ Icc 1 y ×ˢ Icc 1 y | p.1 < p.2} with hF
  have h0 : ∑ p ∈ F, #(p.2 ^ 2 - p.1 ^ 2).divisors =
      ∑ p ∈ Icc 1 y ×ˢ Icc 1 y, #(p.2 ^ 2 - p.1 ^ 2).divisors := by
    refine sum_filter_of_ne fun p _ hne ↦ ?_
    by_contra hlt
    have : p.2 ^ 2 - p.1 ^ 2 = 0 :=
      Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left (not_lt.1 hlt) 2)
    simp [this] at hne
  rw [← h0]
  set g : ℕ × ℕ → ℕ := fun w ↦ #w.1.divisors * #w.2.divisors with hg
  set φ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.2 - p.1, p.2 + p.1) with hφ
  have hinj : Set.InjOn φ F := by
    intro p hp p' hp' h
    rw [mem_coe, hF, mem_filter, mem_product, mem_Icc, mem_Icc] at hp hp'
    simp only [hφ, Prod.mk.injEq] at h
    ext <;> omega
  calc ∑ p ∈ F, #(p.2 ^ 2 - p.1 ^ 2).divisors ≤ ∑ p ∈ F, g (φ p) := by
        refine sum_le_sum fun p _ ↦ ?_
        rw [Nat.sq_sub_sq, mul_comm]
        exact card_divisors_mul_le _ _
    _ = ∑ w ∈ F.image φ, g w := (sum_image hinj).symm
    _ ≤ ∑ w ∈ Icc 1 (2 * y) ×ˢ Icc 1 (2 * y), g w := by
        refine sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_) fun _ _ _ ↦ Nat.zero_le _
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hw
        simp only [hF, mem_filter, mem_product, mem_Icc] at hp
        simp only [hφ, mem_product, mem_Icc]
        omega
    _ = (∑ u ∈ Icc 1 (2 * y), #u.divisors) ^ 2 := by
        rw [sum_product, sq, sum_mul_sum]

/-- Higher powers: `∑_{m < m' ≤ y} d(m'^k - m^k) ≤ 2 k y^(k-1) ∑_{u ≤ y} d(u)` for `k ≥ 3`. -/
theorem sum_divisors_pow_sub_pow_le {k : ℕ} (hk : 3 ≤ k) (y : ℕ) :
    ∑ p ∈ Icc 1 y ×ˢ Icc 1 y, #(p.2 ^ k - p.1 ^ k).divisors ≤
      2 * k * y ^ (k - 1) * ∑ u ∈ Icc 1 y, #u.divisors := by
  set F := {p ∈ Icc 1 y ×ˢ Icc 1 y | p.1 < p.2} with hF
  have h0 : ∑ p ∈ F, #(p.2 ^ k - p.1 ^ k).divisors =
      ∑ p ∈ Icc 1 y ×ˢ Icc 1 y, #(p.2 ^ k - p.1 ^ k).divisors := by
    refine sum_filter_of_ne fun p _ hne ↦ ?_
    by_contra hlt
    have : p.2 ^ k - p.1 ^ k = 0 :=
      Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left (not_lt.1 hlt) k)
    simp [this] at hne
  rw [← h0]
  -- each term
  have hterm : ∀ p ∈ F, #(p.2 ^ k - p.1 ^ k).divisors ≤
      2 * k * y ^ (k - 2) * #(p.2 - p.1).divisors := by
    intro p hp
    simp only [hF, mem_filter, mem_product, mem_Icc] at hp
    obtain ⟨⟨⟨h1, h1y⟩, h2, h2y⟩, hlt⟩ := hp
    set u := p.2 - p.1 with hu
    have hupos : 0 < u := by omega
    obtain ⟨G, hG⟩ : u ∣ p.2 ^ k - p.1 ^ k := Nat.sub_dvd_pow_sub_pow _ _ _
    have hGle : G ≤ k * y ^ (k - 1) := by
      have h := add_pow_le_pow_add p.1 u k
      have e : p.1 + u = p.2 := by omega
      rw [e] at h
      have h' : u * G ≤ u * (k * p.2 ^ (k - 1)) := by
        rw [← hG]; rw [Nat.sub_le_iff_le_add]; linarith
      exact (Nat.le_of_mul_le_mul_left h' hupos).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2y _))
    have hy : 1 ≤ y := by omega
    have hGsq : G ≤ (k * y ^ (k - 2)) ^ 2 := by
      refine hGle.trans ?_
      rw [mul_pow, ← pow_mul]
      have hk2 : k ≤ k ^ 2 := by nlinarith
      exact Nat.mul_le_mul hk2 (Nat.pow_le_pow_right hy (by omega))
    have hsqrt : Nat.sqrt G ≤ k * y ^ (k - 2) := by
      have := Nat.sqrt_le_sqrt hGsq
      rwa [Nat.sqrt_eq'] at this
    calc #(p.2 ^ k - p.1 ^ k).divisors = #(u * G).divisors := by rw [hG]
      _ ≤ #u.divisors * #G.divisors := card_divisors_mul_le _ _
      _ ≤ #u.divisors * (2 * (k * y ^ (k - 2))) :=
          Nat.mul_le_mul_left _ ((card_divisors_le_two_mul_sqrt G).trans
            (Nat.mul_le_mul_left _ hsqrt))
      _ = 2 * k * y ^ (k - 2) * #u.divisors := by ring
  set φ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, p.2 - p.1) with hφ
  have hinj : Set.InjOn φ F := by
    intro p hp p' hp' h
    rw [mem_coe, hF, mem_filter, mem_product, mem_Icc, mem_Icc] at hp hp'
    simp only [hφ, Prod.mk.injEq] at h
    ext <;> omega
  have hsum : ∑ p ∈ F, #(p.2 - p.1).divisors ≤ y * ∑ u ∈ Icc 1 y, #u.divisors := by
    calc ∑ p ∈ F, #(p.2 - p.1).divisors = ∑ w ∈ F.image φ, #w.2.divisors :=
          (sum_image (f := fun w : ℕ × ℕ ↦ #w.2.divisors) hinj).symm
      _ ≤ ∑ w ∈ Icc 1 y ×ˢ Icc 1 y, #w.2.divisors := by
          refine sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_) fun _ _ _ ↦ Nat.zero_le _
          obtain ⟨p, hp, rfl⟩ := mem_image.1 hw
          simp only [hF, mem_filter, mem_product, mem_Icc] at hp
          simp only [hφ, mem_product, mem_Icc]
          omega
      _ = y * ∑ u ∈ Icc 1 y, #u.divisors := by
          simp [sum_product]
  calc ∑ p ∈ F, #(p.2 ^ k - p.1 ^ k).divisors
      ≤ ∑ p ∈ F, 2 * k * y ^ (k - 2) * #(p.2 - p.1).divisors := sum_le_sum hterm
    _ = 2 * k * y ^ (k - 2) * ∑ p ∈ F, #(p.2 - p.1).divisors := by rw [mul_sum]
    _ ≤ 2 * k * y ^ (k - 2) * (y * ∑ u ∈ Icc 1 y, #u.divisors) := Nat.mul_le_mul_left _ hsum
    _ = 2 * k * y ^ (k - 1) * ∑ u ∈ Icc 1 y, #u.divisors := by
        have : y ^ (k - 1) = y ^ (k - 2) * y := by rw [← pow_succ]; congr 1; omega
        rw [this]; ring

end ElliottHalberstam
