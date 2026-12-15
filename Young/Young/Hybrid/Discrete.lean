/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import ElliottHalberstam.LargeSieveCharacters

/-!
# The large sieve for the family `χθ`

For integers `Q, k ≥ 1`, the characters `χθ` with `χ` primitive mod `q`, `q ≤ Q`, `(q, k) = 1`,
and `θ` any character mod `k` (not necessarily primitive) satisfy

`∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} |∑_{n < N} a_n χθ(M + n)|²
    ≤ (4N + 5Q²k + 4) ∑_{n < N} |a_n|²`

(`largeSieve_family`). This is the discrete input of Young's hybrid large sieve (the family of
characters in his norm `Δ(Q, k, T, N)`). Note `Q²k`, not `(Qk)²`.

The proof avoids products of primitive characters. Orthogonality over `θ` splits the sum into
residue classes mod `k`; the Gauss sum of `χ` turns each class into additive characters
`e(b n / q)`; Parseval on `ZMod k` turns the classes back into `e(-s n / k)`; and the points
`b/q − s/k` (`(b, q) = 1`, `0 ≤ s < k`) are distinct and `1/(Q²k)`-separated mod `1`
(`family_spaced`), so the additive large sieve (`ElliottHalberstam.largeSieve`) applies.
-/

open Finset ElliottHalberstam

namespace Young.Hybrid

/-! ### The points `b/q − s/k` -/

/-- Triples `(q, b, s)`: `1 ≤ q ≤ Q` with `(q, k) = 1`, `0 ≤ b < q` with `(b, q) = 1`,
`0 ≤ s < k`. -/
def familyIndex (Q k : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  ((Icc 1 Q).filter fun q ↦ Nat.Coprime q k).sigma fun q ↦
    ({b ∈ range q | Nat.Coprime b q} ×ˢ range k)

/-- The point `b/q − s/k`. -/
noncomputable def familyPoint (k : ℕ) (p : Σ _ : ℕ, ℕ × ℕ) : ℝ :=
  (p.2.1 : ℝ) / p.1 - (p.2.2 : ℝ) / k

theorem mem_familyIndex {Q k : ℕ} {p : Σ _ : ℕ, ℕ × ℕ} :
    p ∈ familyIndex Q k ↔ ((1 ≤ p.1 ∧ p.1 ≤ Q) ∧ Nat.Coprime p.1 k) ∧
      (p.2.1 < p.1 ∧ Nat.Coprime p.2.1 p.1) ∧ p.2.2 < k := by
  simp [familyIndex, mem_sigma, mem_filter, mem_product]

/-- The points `b/q − s/k` are `1/(Q²k)`-separated modulo `1`. -/
theorem family_spaced {Q k : ℕ} (hk : 1 ≤ k) :
    ∀ p ∈ familyIndex Q k, ∀ p' ∈ familyIndex Q k, p ≠ p' →
      1 / ((Q : ℝ) ^ 2 * k) ≤ distInt (familyPoint k p - familyPoint k p') := by
  rintro ⟨q, b, s⟩ hp ⟨q', b', s'⟩ hp' hne
  rw [mem_familyIndex] at hp hp'
  obtain ⟨⟨⟨hq1, hqQ⟩, hqk⟩, ⟨hbq, hcop⟩, hsk⟩ := hp
  obtain ⟨⟨⟨hq1', hqQ'⟩, hqk'⟩, ⟨hbq', hcop'⟩, hsk'⟩ := hp'
  simp only at hq1 hqQ hqk hbq hcop hsk hq1' hqQ' hqk' hbq' hcop' hsk'
  simp only [familyPoint]
  set x : ℝ := (b : ℝ) / q - (s : ℝ) / k - ((b' : ℝ) / q' - (s' : ℝ) / k) with hx
  set z : ℤ := round x with hz
  set m : ℤ := ((b : ℤ) * q' - b' * q) * k - ((s : ℤ) - s') * q * q' - z * q * q' * k with hm
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm0 : m ≠ 0 := by
    intro h0
    have cqk : IsCoprime (q : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.2 hqk
    have cqk' : IsCoprime (q' : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.2 hqk'
    have cqb : IsCoprime (q : ℤ) (b : ℤ) := (Nat.isCoprime_iff_coprime.2 hcop).symm
    have cqb' : IsCoprime (q' : ℤ) (b' : ℤ) := (Nat.isCoprime_iff_coprime.2 hcop').symm
    -- `q ∣ q'`
    have h1 : (q : ℤ) ∣ (q' : ℤ) * ((b : ℤ) * k) :=
      ⟨(b' : ℤ) * k + ((s : ℤ) - s') * q' + z * q' * k, by linear_combination h0⟩
    have d1 : q ∣ q' := Int.natCast_dvd_natCast.1 ((cqb.mul_right cqk).dvd_of_dvd_mul_right h1)
    -- `q' ∣ q`
    have h2 : (q' : ℤ) ∣ (q : ℤ) * ((b' : ℤ) * k) :=
      ⟨(b : ℤ) * k - ((s : ℤ) - s') * q - z * q * k, by linear_combination -h0⟩
    have d2 : q' ∣ q :=
      Int.natCast_dvd_natCast.1 ((cqb'.mul_right cqk').dvd_of_dvd_mul_right h2)
    have hqq : q = q' := Nat.dvd_antisymm d1 d2
    subst hqq
    have hqpos : (0 : ℤ) < q := by exact_mod_cast hq1
    have h0' : ((b : ℤ) - b') * k = q * (((s : ℤ) - s') + z * k) := by
      have : (q : ℤ) * (((b : ℤ) - b') * k - ((s : ℤ) - s') * q - z * q * k) = 0 := by
        linear_combination h0
      rcases mul_eq_zero.1 this with h | h
      · omega
      · linear_combination h
    have h3 : (q : ℤ) ∣ ((b : ℤ) - b') * k := ⟨_, h0'⟩
    have h4 : (q : ℤ) ∣ (b : ℤ) - b' := cqk.dvd_of_dvd_mul_right h3
    have h5 : |(b : ℤ) - b'| < q := by rw [abs_lt]; constructor <;> omega
    have hbb : (b : ℤ) - b' = 0 := Int.eq_zero_of_abs_lt_dvd h4 h5
    rw [hbb, zero_mul] at h0'
    have h6 : ((s : ℤ) - s') + z * k = 0 := by
      rcases mul_eq_zero.1 h0'.symm with h | h
      · omega
      · exact h
    have h7 : (k : ℤ) ∣ (s : ℤ) - s' := ⟨-z, by linear_combination h6⟩
    have h8 : |(s : ℤ) - s'| < k := by rw [abs_lt]; constructor <;> omega
    have hss : (s : ℤ) - s' = 0 := Int.eq_zero_of_abs_lt_dvd h7 h8
    have hb : b = b' := by omega
    have hs : s = s' := by omega
    subst hb hs
    exact hne rfl
  have hxz : x - z = (m : ℝ) / ((q : ℝ) * q' * k) := by
    rw [hx, hm]; push_cast; field_simp; ring
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
  rw [distInt, hxz, abs_div, abs_of_pos (show (0 : ℝ) < q * q' * k by positivity)]
  have hqq' : (q : ℝ) * q' * k ≤ (Q : ℝ) ^ 2 * k := by
    have h1 : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have h2 : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
    have : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hk0.le
  calc 1 / ((Q : ℝ) ^ 2 * k) ≤ 1 / ((q : ℝ) * q' * k) :=
        one_div_le_one_div_of_le (by positivity) hqq'
    _ ≤ |(m : ℝ)| / ((q : ℝ) * q' * k) := by gcongr

/-- The additive large sieve at the points `b/q − s/k`. -/
theorem largeSieve_familyPoints {Q k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (M : ℝ) (N : ℕ)
    (a : ℕ → ℂ) :
    ∑ q ∈ (Icc 1 Q).filter (fun q ↦ Nat.Coprime q k), ∑ b ∈ range q with Nat.Coprime b q,
      ∑ s ∈ range k, ‖∑ n ∈ range N, a n * eC ((M + n) * ((b : ℝ) / q - (s : ℝ) / k))‖ ^ 2 ≤
      (4 * N + 5 * ((Q : ℝ) ^ 2 * k) + 4) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h := largeSieve (familyPoint k) (familyIndex Q k) (δ := 1 / ((Q : ℝ) ^ 2 * k))
    (by positivity) (family_spaced hk) M N a
  rw [familyIndex, sum_sigma] at h
  simp_rw [sum_product] at h
  have e : (5 : ℝ) / (1 / ((Q : ℝ) ^ 2 * k)) = 5 * ((Q : ℝ) ^ 2 * k) := by field_simp
  rw [e] at h
  exact h

/-! ### Orthogonality over `θ` and Parseval on `ZMod k` -/

section zmod

variable {k : ℕ} [NeZero k]

theorem sum_zmod_eq_sum_range {β : Type*} [AddCommMonoid β] (g : ZMod k → β) :
    ∑ j : ZMod k, g j = ∑ s ∈ range k, g (s : ZMod k) := by
  symm
  refine sum_bij (fun s _ ↦ (s : ZMod k)) (fun _ _ ↦ mem_univ _) (fun s hs s' hs' h ↦ ?_)
    (fun j _ ↦ ⟨j.val, mem_range.2 (ZMod.val_lt j), ZMod.natCast_zmod_val j⟩) (fun _ _ ↦ rfl)
  rw [mem_range] at hs hs'
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hs, ZMod.val_natCast_of_lt hs'] at this

/-- Orthogonality of the characters mod `k`, for a sum over a finite set:
`∑_θ |∑_n d_n θ(c_n)|² ≤ φ(k) ∑_{j mod k} |∑_{c_n = j} d_n|²`. -/
theorem sum_char_normSq_le (t : Finset ℕ) (d : ℕ → ℂ) (c : ℕ → ZMod k) :
    ∑ θ : DirichletCharacter ℂ k, ‖∑ n ∈ t, d n * θ (c n)‖ ^ 2 ≤
      k.totient * ∑ j : ZMod k, ‖∑ n ∈ t with c n = j, d n‖ ^ 2 := by
  have h1 : ∀ θ : DirichletCharacter ℂ k,
      ∑ n ∈ t, d n * θ (c n) = ∑ j : ZMod k, θ j * ∑ n ∈ t with c n = j, d n := by
    intro θ
    rw [← sum_fiberwise t c (fun n ↦ d n * θ (c n))]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [(mem_filter.1 hn).2, mul_comm]
  simp_rw [h1]
  rw [sum_characters_normSq]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity) (by positivity)

/-- Parseval on `ZMod k`, in the form used below:
`k ∑_{j mod k} |∑_{c_n ≡ j} x_n|² = ∑_{s < k} |∑_n x_n e(−c_n s / k)|²`. -/
theorem parseval_classes (t : Finset ℕ) (x : ℕ → ℂ) (c : ℕ → ℤ) :
    (k : ℝ) * ∑ j : ZMod k, ‖∑ n ∈ t with ((c n : ℤ) : ZMod k) = j, x n‖ ^ 2 =
      ∑ s ∈ range k, ‖∑ n ∈ t, x n * eC ((c n : ℝ) * (-(s : ℝ) / k))‖ ^ 2 := by
  set Φ : ZMod k → ℂ := fun j ↦ ∑ n ∈ t with ((c n : ℤ) : ZMod k) = j, x n with hΦ
  have h := parseval_zmod Φ
  rw [← h, sum_zmod_eq_sum_range]
  refine sum_congr rfl fun s _ ↦ ?_
  congr 2
  have h2 : ∀ j : ZMod k, ZMod.stdAddChar (-(j * (s : ZMod k))) * Φ j =
      ∑ n ∈ t with ((c n : ℤ) : ZMod k) = j,
        x n * ZMod.stdAddChar (-((s : ZMod k) * ((c n : ℤ) : ZMod k))) := by
    intro j
    rw [hΦ, mul_sum]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [(mem_filter.1 hn).2]; ring_nf
  simp_rw [h2]
  rw [sum_fiberwise t (fun n ↦ ((c n : ℤ) : ZMod k))
    (fun n ↦ x n * ZMod.stdAddChar (-((s : ZMod k) * ((c n : ℤ) : ZMod k))))]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [stdAddChar_eq_eC]

end zmod

/-! ### One modulus `q` -/

theorem norm_sum_conj_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : Finset ℕ)
    (a : ℕ → ℂ) (c : ℕ → ZMod q) :
    ‖∑ n ∈ t, (starRingEnd ℂ) (a n) * χ⁻¹ (-(c n))‖ = ‖∑ n ∈ t, a n * χ (c n)‖ := by
  have h1 : ∑ n ∈ t, (starRingEnd ℂ) (a n) * χ⁻¹ (-(c n)) =
      χ⁻¹ (-1) * (starRingEnd ℂ) (∑ n ∈ t, a n * χ (c n)) := by
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, ← MulChar.star_apply' χ, ← MulChar.star_apply' χ,
      show (-(c n)) = -1 * c n by ring, map_mul, star_mul']
    simp only [RCLike.star_def]
    ring
  have h2 : ‖χ⁻¹ (-1 : ZMod q)‖ = 1 := by
    have : IsUnit (-1 : ZMod q) := isUnit_one.neg
    obtain ⟨u, hu⟩ := this
    rw [← hu]; exact χ⁻¹.unit_norm_eq_one u
  rw [h1, norm_mul, h2, one_mul, RCLike.norm_conj]

theorem norm_sum_conj_eC (t : Finset ℕ) (a : ℕ → ℂ) (y : ℕ → ℝ) :
    ‖∑ n ∈ t, (starRingEnd ℂ) (a n) * eC (-(y n))‖ = ‖∑ n ∈ t, a n * eC (y n)‖ := by
  have : ∑ n ∈ t, (starRingEnd ℂ) (a n) * eC (-(y n)) =
      (starRingEnd ℂ) (∑ n ∈ t, a n * eC (y n)) := by
    rw [map_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, eC_neg]
  rw [this, RCLike.norm_conj]

open scoped Classical in
/-- One modulus `q` coprime to `k`:
`q ∑*_χ ∑_θ |∑_n a_n χθ(M+n)|² ≤ (φ(q) φ(k)/k) ∑_{(b,q)=1} ∑_{s<k} |∑_n a_n e((M+n)(b/q − s/k))|²`.
-/
theorem sum_primitive_theta_le {q k : ℕ} [NeZero q] [NeZero k] (M : ℤ) (N : ℕ) (a : ℕ → ℂ) :
    (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∑ θ : DirichletCharacter ℂ k,
        ‖∑ n ∈ range N, a n * χ ((M + n : ℤ) : ZMod q) * θ ((M + n : ℤ) : ZMod k)‖ ^ 2 ≤
      q.totient * k.totient / k * ∑ b ∈ range q with Nat.Coprime b q, ∑ s ∈ range k,
        ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * ((b : ℝ) / q - (s : ℝ) / k))‖ ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  -- the coefficients restricted to the class `j` mod `k`
  set A : ZMod k → ℕ → ℂ := fun j n ↦ if ((M + n : ℤ) : ZMod k) = j then a n else 0 with hA
  -- Step A: orthogonality over `θ`
  have stepA : ∀ χ : DirichletCharacter ℂ q,
      ∑ θ : DirichletCharacter ℂ k,
          ‖∑ n ∈ range N, a n * χ ((M + n : ℤ) : ZMod q) * θ ((M + n : ℤ) : ZMod k)‖ ^ 2 ≤
        k.totient * ∑ j : ZMod k, ‖∑ n ∈ range N, A j n * χ ((M + n : ℤ) : ZMod q)‖ ^ 2 := by
    intro χ
    refine le_trans (le_of_eq ?_) (sum_char_normSq_le (range N)
      (fun n ↦ a n * χ ((M + n : ℤ) : ZMod q)) (fun n ↦ ((M + n : ℤ) : ZMod k))) |>.trans
      (le_of_eq ?_)
    · rfl
    · congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      congr 2
      rw [sum_filter]
      refine sum_congr rfl fun n _ ↦ ?_
      simp only [hA]; split_ifs <;> simp
  -- Step B: Gauss sums, for each class `j`
  have stepB : ∀ j : ZMod k,
      (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ range N, A j n * χ ((M + n : ℤ) : ZMod q)‖ ^ 2 ≤
        q.totient * ∑ b ∈ range q with Nat.Coprime b q,
          ‖∑ n ∈ range N, A j n * eC (((M : ℝ) + n) * ((b : ℝ) / q))‖ ^ 2 := by
    intro j
    have h := sum_primitive_le M N (fun n ↦ (starRingEnd ℂ) (A j n)) (q := q)
    simp only [norm_sum_conj_inv] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun b _ ↦ ?_
    congr 1
    have := norm_sum_conj_eC (range N) (A j) (fun n ↦ ((M : ℝ) + n) * ((b : ℝ) / q))
    rw [← this]
    congr 1
    refine sum_congr rfl fun n _ ↦ ?_
    congr 2; ring
  -- Step C: Parseval mod `k`, for each `b`
  have stepC : ∀ b : ℕ,
      ∑ j : ZMod k, ‖∑ n ∈ range N, A j n * eC (((M : ℝ) + n) * ((b : ℝ) / q))‖ ^ 2 =
        (1 / k) * ∑ s ∈ range k,
          ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * ((b : ℝ) / q - (s : ℝ) / k))‖ ^ 2 := by
    intro b
    have h := parseval_classes (k := k) (range N)
      (fun n ↦ a n * eC (((M : ℝ) + n) * ((b : ℝ) / q))) (fun n ↦ M + n)
    have e1 : ∑ j : ZMod k, ‖∑ n ∈ range N, A j n * eC (((M : ℝ) + n) * ((b : ℝ) / q))‖ ^ 2 =
        ∑ j : ZMod k, ‖∑ n ∈ (range N).filter (fun n : ℕ ↦ ((M + n : ℤ) : ZMod k) = j),
          a n * eC (((M : ℝ) + n) * ((b : ℝ) / q))‖ ^ 2 := by
      refine sum_congr rfl fun j _ ↦ ?_
      congr 2
      rw [sum_filter]
      refine sum_congr rfl fun n _ ↦ ?_
      simp only [hA]; split_ifs <;> simp
    have e2 : ∑ s ∈ range k, ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * ((b : ℝ) / q)) *
          eC (((M + n : ℤ) : ℝ) * (-(s : ℝ) / k))‖ ^ 2 =
        ∑ s ∈ range k,
          ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * ((b : ℝ) / q - (s : ℝ) / k))‖ ^ 2 := by
      refine sum_congr rfl fun s _ ↦ ?_
      congr 2
      refine sum_congr rfl fun n _ ↦ ?_
      rw [mul_assoc, ← eC_add]
      push_cast
      congr 2; ring
    rw [e1, ← e2, ← h, one_div, ← mul_assoc, inv_mul_cancel₀ hk0.ne', one_mul]
  calc (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∑ θ : DirichletCharacter ℂ k,
        ‖∑ n ∈ range N, a n * χ ((M + n : ℤ) : ZMod q) * θ ((M + n : ℤ) : ZMod k)‖ ^ 2
      ≤ (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          k.totient * ∑ j : ZMod k, ‖∑ n ∈ range N, A j n * χ ((M + n : ℤ) : ZMod q)‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ ↦ stepA χ) (by positivity)
    _ = k.totient * ∑ j : ZMod k, (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ range N, A j n * χ ((M + n : ℤ) : ZMod q)‖ ^ 2 := by
        simp_rw [← mul_sum]; rw [sum_comm]; ring
    _ ≤ k.totient * ∑ j : ZMod k, q.totient * ∑ b ∈ range q with Nat.Coprime b q,
          ‖∑ n ∈ range N, A j n * eC (((M : ℝ) + n) * ((b : ℝ) / q))‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ stepB j) (by positivity)
    _ = q.totient * k.totient * ∑ b ∈ range q with Nat.Coprime b q, ∑ j : ZMod k,
          ‖∑ n ∈ range N, A j n * eC (((M : ℝ) + n) * ((b : ℝ) / q))‖ ^ 2 := by
        simp_rw [← mul_sum]; rw [sum_comm]; ring
    _ = _ := by
        simp_rw [stepC, ← mul_sum]; ring

open scoped Classical in
/-- **The large sieve for the family `χθ`.** For `Q, k ≥ 1`,
`∑_{q ≤ Q, (q,k)=1} (q/φ(q)) ∑*_{χ mod q} ∑_{θ mod k} |∑_{n<N} a_n χ(M+n) θ(M+n)|²
  ≤ (4N + 5Q²k + 4) ∑_{n<N} |a_n|²`. -/
theorem largeSieve_family {Q k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (M : ℤ) (N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ (Icc 1 Q).filter (fun q ↦ Nat.Coprime q k), (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ∑ θ : DirichletCharacter ℂ k,
          ‖∑ n ∈ range N, a n * χ ((M + n : ℤ) : ZMod q) * θ ((M + n : ℤ) : ZMod k)‖ ^ 2 ≤
      (4 * N + 5 * ((Q : ℝ) ^ 2 * k) + 4) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  have : NeZero k := ⟨by omega⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hφk : (k.totient : ℝ) / k ≤ 1 := by
    rw [div_le_one hk0]; exact_mod_cast Nat.totient_le k
  have hφk0 : (0 : ℝ) ≤ (k.totient : ℝ) / k := by positivity
  have hS : 0 ≤ ∑ q ∈ (Icc 1 Q).filter (fun q ↦ Nat.Coprime q k),
      ∑ b ∈ range q with Nat.Coprime b q, ∑ s ∈ range k,
        ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * ((b : ℝ) / q - (s : ℝ) / k))‖ ^ 2 := by
    positivity
  calc _ ≤ ∑ q ∈ (Icc 1 Q).filter (fun q ↦ Nat.Coprime q k), (k.totient : ℝ) / k *
          ∑ b ∈ range q with Nat.Coprime b q, ∑ s ∈ range k,
            ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * ((b : ℝ) / q - (s : ℝ) / k))‖ ^ 2 := by
        refine sum_le_sum fun q hq ↦ ?_
        have hq1 : 1 ≤ q := (mem_Icc.1 (mem_filter.1 hq).1).1
        have : NeZero q := ⟨by omega⟩
        have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq1
        have h := sum_primitive_theta_le (q := q) (k := k) M N a
        rw [div_mul_eq_mul_div, div_le_iff₀ hφ]
        calc _ ≤ _ := h
          _ = _ := by ring
    _ = (k.totient : ℝ) / k * ∑ q ∈ (Icc 1 Q).filter (fun q ↦ Nat.Coprime q k),
          ∑ b ∈ range q with Nat.Coprime b q, ∑ s ∈ range k,
            ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * ((b : ℝ) / q - (s : ℝ) / k))‖ ^ 2 := by
        rw [mul_sum]
    _ ≤ 1 * ∑ q ∈ (Icc 1 Q).filter (fun q ↦ Nat.Coprime q k),
          ∑ b ∈ range q with Nat.Coprime b q, ∑ s ∈ range k,
            ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * ((b : ℝ) / q - (s : ℝ) / k))‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hφk hS
    _ ≤ _ := by rw [one_mul]; exact largeSieve_familyPoints hQ hk M N a

end Young.Hybrid
