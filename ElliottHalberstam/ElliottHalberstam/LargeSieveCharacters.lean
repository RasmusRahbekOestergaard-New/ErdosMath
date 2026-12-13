import ElliottHalberstam.LargeSieve

/-!
# The large sieve for Dirichlet characters

The multiplicative form of the large sieve inequality:

`∑_{q ≤ Q} (q/φ(q)) ∑*_{χ mod q} |∑_{n < N} a_n χ(M + n)|² ≤ (4N + 5Q² + 4) ∑_{n < N} |a_n|²`,

where `∑*` runs over the primitive Dirichlet characters mod `q` (`largeSieve_characters`).

It follows from the additive large sieve (`largeSieve`) in three steps:

* the Farey fractions `b/q`, `q ≤ Q`, `(b, q) = 1`, are `1/Q²`-separated mod `1`
  (`farey_spaced`), so the additive large sieve applies to them (`largeSieve_farey`);
* for a primitive character `χ` mod `q`, the Gauss sum `τ(χ)` has `|τ(χ)|² = q`
  (`norm_gaussSum_sq`) and `τ(χ) ∑_n a_n χ⁻¹(−c_n) = ∑_j χ(j) ∑_n a_n e(−j c_n / q)`
  (`gaussSum_mul_sum`);
* by orthogonality of characters, `∑_χ |∑_j χ(j) U(j)|² = φ(q) ∑_{j unit} |U(j)|²`
  (`sum_characters_normSq`).
-/

open Finset

namespace ElliottHalberstam

/-! ### Farey fractions -/

/-- The pairs `(q, b)` with `1 ≤ q ≤ Q`, `0 ≤ b < q`, `(b, q) = 1`. -/
def fareyIndex (Q : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 Q).sigma fun q ↦ {b ∈ range q | Nat.Coprime b q}

/-- The point `−b/q` attached to the pair `(q, b)`. -/
noncomputable def fareyPoint (p : Σ _ : ℕ, ℕ) : ℝ := -(p.2 : ℝ) / p.1

theorem mem_fareyIndex {Q : ℕ} {p : Σ _ : ℕ, ℕ} :
    p ∈ fareyIndex Q ↔ (1 ≤ p.1 ∧ p.1 ≤ Q) ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1 := by
  simp [fareyIndex, mem_sigma, mem_filter]

/-- Distinct Farey fractions with denominators `≤ Q` are `1/Q²`-separated modulo `1`. -/
theorem farey_spaced {Q : ℕ} : ∀ p ∈ fareyIndex Q, ∀ p' ∈ fareyIndex Q, p ≠ p' →
    1 / (Q : ℝ) ^ 2 ≤ distInt (fareyPoint p - fareyPoint p') := by
  rintro ⟨q, b⟩ hp ⟨q', b'⟩ hp' hne
  rw [mem_fareyIndex] at hp hp'
  obtain ⟨⟨hq1, hqQ⟩, hbq, hcop⟩ := hp
  obtain ⟨⟨hq1', hqQ'⟩, hbq', hcop'⟩ := hp'
  simp only at hq1 hqQ hbq hcop hq1' hqQ' hbq' hcop'
  simp only [fareyPoint]
  set x : ℝ := -(b : ℝ) / q - -(b' : ℝ) / q' with hx
  set z : ℤ := round x with hz
  set m : ℤ := (b' : ℤ) * q - b * q' - z * q * q' with hm
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le hq0 (by exact_mod_cast hqQ)
  have hm0 : m ≠ 0 := by
    intro h0
    have hqpos : (0 : ℤ) < q := by exact_mod_cast hq1
    -- `q' ∣ q`
    have h1 : (q' : ℤ) ∣ (q : ℤ) * b' := ⟨b + z * q, by rw [hm] at h0; linarith⟩
    have c1 : IsCoprime (q' : ℤ) (b' : ℤ) := (Nat.isCoprime_iff_coprime.2 hcop').symm
    have d1 : q' ∣ q := Int.natCast_dvd_natCast.1 (c1.dvd_of_dvd_mul_right h1)
    -- `q ∣ q'`
    have h2 : (q : ℤ) ∣ (q' : ℤ) * b := ⟨b' - z * q', by rw [hm] at h0; linarith⟩
    have c2 : IsCoprime (q : ℤ) (b : ℤ) := (Nat.isCoprime_iff_coprime.2 hcop).symm
    have d2 : q ∣ q' := Int.natCast_dvd_natCast.1 (c2.dvd_of_dvd_mul_right h2)
    have hqq : q = q' := Nat.dvd_antisymm d2 d1
    subst hqq
    have h3 : (q : ℤ) ∣ (b' : ℤ) - b := ⟨z, by rw [hm] at h0; nlinarith⟩
    have h4 : |(b' : ℤ) - b| < q := by rw [abs_lt]; constructor <;> omega
    have h5 := Int.eq_zero_of_abs_lt_dvd h3 h4
    exact hne (by congr 1; omega)
  have hxz : x - z = (m : ℝ) / ((q : ℝ) * q') := by
    rw [hx, hm]; push_cast; field_simp; ring
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have := Int.one_le_abs hm0
    exact_mod_cast this
  rw [distInt, hxz, abs_div, abs_of_pos (mul_pos hq0 hq0')]
  have hqq' : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by
    have h1 : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have h2 : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
    nlinarith
  calc 1 / (Q : ℝ) ^ 2 ≤ 1 / ((q : ℝ) * q') :=
        one_div_le_one_div_of_le (mul_pos hq0 hq0') hqq'
    _ ≤ |(m : ℝ)| / ((q : ℝ) * q') := by gcongr

/-- The additive large sieve at the Farey fractions. -/
theorem largeSieve_farey {Q : ℕ} (hQ : 1 ≤ Q) (M : ℝ) (N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, ∑ b ∈ range q with Nat.Coprime b q,
        ‖∑ n ∈ range N, a n * eC ((M + n) * (-(b : ℝ) / q))‖ ^ 2 ≤
      (4 * N + 5 * (Q : ℝ) ^ 2 + 4) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h := largeSieve fareyPoint (fareyIndex Q) (δ := 1 / (Q : ℝ) ^ 2) (by positivity)
    farey_spaced M N a
  rw [fareyIndex, sum_sigma] at h
  have e : (5 : ℝ) / (1 / (Q : ℝ) ^ 2) = 5 * (Q : ℝ) ^ 2 := by field_simp
  rw [e] at h
  exact h

/-! ### Additive characters of `ZMod q` -/

section zmod

variable {q : ℕ} [NeZero q]

theorem norm_stdAddChar (x : ZMod q) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

theorem conj_stdAddChar (x : ZMod q) :
    (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [← Complex.inv_eq_conj (norm_stdAddChar x), AddChar.map_neg_eq_inv]

theorem sum_stdAddChar_mul (t : ZMod q) :
    ∑ i : ZMod q, ZMod.stdAddChar (t * i) = if t = 0 then (q : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

/-- Parseval for the discrete Fourier transform on `ZMod q`. -/
theorem parseval_zmod (Φ : ZMod q → ℂ) :
    ∑ k : ZMod q, ‖∑ j : ZMod q, ZMod.stdAddChar (-(j * k)) * Φ j‖ ^ 2 =
      q * ∑ j : ZMod q, ‖Φ j‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, conj_stdAddChar, sum_mul_sum]
  calc ∑ k : ZMod q, ∑ j : ZMod q, ∑ j' : ZMod q,
        ZMod.stdAddChar (-(j * k)) * Φ j *
          (ZMod.stdAddChar (-(-(j' * k))) * (starRingEnd ℂ) (Φ j'))
      = ∑ j : ZMod q, ∑ j' : ZMod q, Φ j * (starRingEnd ℂ) (Φ j') *
          ∑ k : ZMod q, ZMod.stdAddChar ((j' - j) * k) := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun j' _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        have : ZMod.stdAddChar ((j' - j) * k) =
            ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (-(-(j' * k))) := by
          rw [← AddChar.map_add_eq_mul]; congr 1; ring
        rw [this]; ring
    _ = ∑ j : ZMod q, Φ j * (starRingEnd ℂ) (Φ j) * q := by
        refine sum_congr rfl fun j _ ↦ ?_
        simp_rw [sum_stdAddChar_mul]
        rw [sum_eq_single j (fun j' _ hne ↦ by simp [sub_eq_zero, hne]) (by simp)]
        simp
    _ = (q : ℂ) * ∑ j : ZMod q, Φ j * (starRingEnd ℂ) (Φ j) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring

/-! ### Gauss sums of primitive characters -/

theorem sum_stdAddChar_mul_char {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (k : ZMod q) :
    ∑ j : ZMod q, ZMod.stdAddChar (-(j * k)) * χ j =
      χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar := by
  have h := hχ.fourierTransform_eq_inv_mul_gaussSum k
  rw [ZMod.dft_apply] at h
  simpa only [smul_eq_mul] using h

/-- For a primitive character `χ` mod `q`, `|τ(χ)|² = q`. -/
theorem norm_gaussSum_sq {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = q := by
  have h1 := parseval_zmod (fun j ↦ χ j)
  simp_rw [sum_stdAddChar_mul_char hχ, norm_mul, mul_pow] at h1
  have h2 : ∑ k : ZMod q, ‖χ⁻¹ (-k)‖ ^ 2 = ∑ j : ZMod q, ‖χ j‖ ^ 2 := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod q)) fun k ↦ ‖χ⁻¹ (-k)‖ ^ 2]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [Equiv.neg_apply, neg_neg]
    rw [← MulChar.star_apply', norm_star]
  have hP : 0 < ∑ j : ZMod q, ‖χ j‖ ^ 2 := by
    refine lt_of_lt_of_le ?_ (single_le_sum (fun j _ ↦ sq_nonneg ‖χ j‖) (mem_univ 1))
    simp
  rw [← sum_mul, h2] at h1
  have h3 : (∑ j : ZMod q, ‖χ j‖ ^ 2) * ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 =
      (∑ j : ZMod q, ‖χ j‖ ^ 2) * q := by rw [h1]; ring
  exact mul_left_cancel₀ hP.ne' h3

/-- `τ(χ) ∑_n a_n χ⁻¹(−c_n) = ∑_j χ(j) ∑_n a_n e(−j c_n / q)` for primitive `χ`. -/
theorem gaussSum_mul_sum {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {κ : Type*}
    (t : Finset κ) (a : κ → ℂ) (c : κ → ZMod q) :
    gaussSum χ ZMod.stdAddChar * ∑ n ∈ t, a n * χ⁻¹ (-(c n)) =
      ∑ j : ZMod q, χ j * ∑ n ∈ t, a n * ZMod.stdAddChar (-(j * c n)) := by
  calc gaussSum χ ZMod.stdAddChar * ∑ n ∈ t, a n * χ⁻¹ (-(c n))
      = ∑ n ∈ t, a n * (χ⁻¹ (-(c n)) * gaussSum χ ZMod.stdAddChar) := by
        rw [mul_sum]; exact sum_congr rfl fun n _ ↦ by ring
    _ = ∑ n ∈ t, a n * ∑ j : ZMod q, ZMod.stdAddChar (-(j * c n)) * χ j := by
        simp_rw [sum_stdAddChar_mul_char hχ]
    _ = ∑ n ∈ t, ∑ j : ZMod q, χ j * (a n * ZMod.stdAddChar (-(j * c n))) :=
        sum_congr rfl fun n _ ↦ by
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : ZMod q, ∑ n ∈ t, χ j * (a n * ZMod.stdAddChar (-(j * c n))) := sum_comm
    _ = ∑ j : ZMod q, χ j * ∑ n ∈ t, a n * ZMod.stdAddChar (-(j * c n)) :=
        sum_congr rfl fun j _ ↦ by rw [mul_sum]

/-! ### Orthogonality of Dirichlet characters -/

theorem sum_conj_char_mul_char (j' j : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ j') * χ j =
      if IsUnit j' ∧ j' = j then (q.totient : ℂ) else 0 := by
  by_cases hu : IsUnit j'
  · have hc : ∀ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ j') = χ j'⁻¹ := fun χ ↦ by
      have h1 : χ j'⁻¹ * χ j' = 1 := by
        rw [← map_mul, ZMod.inv_mul_of_unit j' hu, map_one]
      have hn : ‖χ j'‖ = 1 := by
        obtain ⟨u, rfl⟩ := hu; exact χ.unit_norm_eq_one u
      rw [← Complex.inv_eq_conj hn]
      exact (eq_inv_of_mul_eq_one_left h1).symm
    simp_rw [hc]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu j]
    simp [hu]
  · simp [hu, MulChar.map_nonunit _ hu]

/-- `∑_χ |∑_j χ(j) U(j)|² = φ(q) ∑_{j unit} |U(j)|²`. -/
theorem sum_characters_normSq (U : ZMod q → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ j : ZMod q, χ j * U j‖ ^ 2 =
      q.totient * ∑ j : ZMod q with IsUnit j, ‖U j‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, sum_mul_sum]
  calc ∑ χ : DirichletCharacter ℂ q, ∑ j : ZMod q, ∑ j' : ZMod q,
        χ j * U j * ((starRingEnd ℂ) (χ j') * (starRingEnd ℂ) (U j'))
      = ∑ j : ZMod q, ∑ j' : ZMod q, U j * (starRingEnd ℂ) (U j') *
          ∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ j') * χ j := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun j' _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun χ _ ↦ by ring
    _ = ∑ j : ZMod q, if IsUnit j then (q.totient : ℂ) * (U j * (starRingEnd ℂ) (U j))
          else 0 := by
        refine sum_congr rfl fun j _ ↦ ?_
        simp_rw [sum_conj_char_mul_char]
        rw [sum_eq_single j (fun j' _ hne ↦ by simp [hne]) (by simp)]
        by_cases hu : IsUnit j
        · simp [hu]; ring
        · simp [hu]
    _ = (q.totient : ℂ) * ∑ j : ZMod q with IsUnit j, U j * (starRingEnd ℂ) (U j) := by
        rw [← sum_filter, mul_sum]

theorem sum_isUnit_eq (g : ZMod q → ℝ) :
    ∑ j : ZMod q with IsUnit j, g j = ∑ b ∈ range q with Nat.Coprime b q, g (b : ZMod q) := by
  symm
  refine sum_bij (fun b _ ↦ (b : ZMod q)) (fun b hb ↦ ?_) (fun b hb b' hb' h ↦ ?_)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · rw [mem_filter] at hb
    exact mem_filter.2 ⟨mem_univ _, (ZMod.isUnit_iff_coprime b q).2 hb.2⟩
  · rw [mem_filter, mem_range] at hb hb'
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hb.1, ZMod.val_natCast_of_lt hb'.1] at this
  · rw [mem_filter] at hj
    refine ⟨j.val, mem_filter.2 ⟨mem_range.2 (ZMod.val_lt j), ?_⟩, ZMod.natCast_zmod_val j⟩
    exact (ZMod.isUnit_iff_coprime j.val q).1 (by rw [ZMod.natCast_zmod_val]; exact hj.2)

theorem stdAddChar_eq_eC (b : ℕ) (m : ℤ) :
    ZMod.stdAddChar (-((b : ZMod q) * (m : ZMod q))) = eC ((m : ℝ) * (-(b : ℝ) / q)) := by
  have h : (-((b : ZMod q) * (m : ZMod q))) = ((-(b * m) : ℤ) : ZMod q) := by push_cast; ring
  rw [h, ZMod.stdAddChar_coe, eC]
  congr 1
  push_cast
  ring

/-! ### The large sieve for characters -/

open scoped Classical in
/-- The contribution of one modulus:
`q ∑*_χ |∑_n a_n χ⁻¹(−(M + n))|² ≤ φ(q) ∑_{(b, q) = 1} |∑_n a_n e(−(M + n) b / q)|²`. -/
theorem sum_primitive_le (M : ℤ) (N : ℕ) (a : ℕ → ℂ) :
    (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ n ∈ range N, a n * χ⁻¹ (-((M + n : ℤ) : ZMod q))‖ ^ 2 ≤
      q.totient * ∑ b ∈ range q with Nat.Coprime b q,
        ‖∑ n ∈ range N, a n * eC (((M : ℝ) + n) * (-(b : ℝ) / q))‖ ^ 2 := by
  set U : ZMod q → ℂ := fun j ↦
    ∑ n ∈ range N, a n * ZMod.stdAddChar (-(j * ((M + n : ℤ) : ZMod q))) with hU
  have h1 : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      (q : ℝ) * ‖∑ n ∈ range N, a n * χ⁻¹ (-((M + n : ℤ) : ZMod q))‖ ^ 2 =
        ‖∑ j : ZMod q, χ j * U j‖ ^ 2 := by
    intro χ hχ
    have h := gaussSum_mul_sum hχ (range N) a (fun n ↦ ((M + n : ℤ) : ZMod q))
    rw [← norm_gaussSum_sq hχ, ← mul_pow, ← norm_mul, h]
  have hUb : ∀ b : ℕ, U (b : ZMod q) =
      ∑ n ∈ range N, a n * eC (((M : ℝ) + n) * (-(b : ℝ) / q)) := by
    intro b
    simp only [hU]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [stdAddChar_eq_eC]; push_cast; rfl
  calc (q : ℝ) * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ n ∈ range N, a n * χ⁻¹ (-((M + n : ℤ) : ZMod q))‖ ^ 2
      = ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, ‖∑ j : ZMod q, χ j * U j‖ ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun χ hχ ↦ h1 χ (mem_filter.1 hχ).2
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖∑ j : ZMod q, χ j * U j‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = q.totient * ∑ j : ZMod q with IsUnit j, ‖U j‖ ^ 2 := sum_characters_normSq U
    _ = q.totient * ∑ b ∈ range q with Nat.Coprime b q, ‖U (b : ZMod q)‖ ^ 2 := by
        rw [sum_isUnit_eq fun j ↦ ‖U j‖ ^ 2]
    _ = _ := by simp_rw [hUb]

end zmod

open scoped Classical in
/-- The large sieve for characters, in the form that comes out of the Gauss sum identity. -/
theorem largeSieve_characters_inv {Q : ℕ} (hQ : 1 ≤ Q) (M : ℤ) (N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ range N, a n * χ⁻¹ (-((M + n : ℤ) : ZMod q))‖ ^ 2 ≤
      (4 * N + 5 * (Q : ℝ) ^ 2 + 4) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  refine le_trans (sum_le_sum fun q hq ↦ ?_) (largeSieve_farey hQ (M : ℝ) N a)
  rw [mem_Icc] at hq
  have : NeZero q := ⟨by omega⟩
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq.1
  rw [div_mul_eq_mul_div, div_le_iff₀ hφ, mul_comm _ (q.totient : ℝ)]
  exact sum_primitive_le M N a

open scoped Classical in
/-- **The large sieve inequality for Dirichlet characters.**
`∑_{q ≤ Q} (q/φ(q)) ∑*_{χ mod q} |∑_{n < N} a_n χ(M + n)|² ≤ (4N + 5Q² + 4) ∑_{n < N} |a_n|²`,
the inner sum being over the primitive characters mod `q`. -/
theorem largeSieve_characters {Q : ℕ} (hQ : 1 ≤ Q) (M : ℤ) (N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ range N, a n * χ ((M + n : ℤ) : ZMod q)‖ ^ 2 ≤
      (4 * N + 5 * (Q : ℝ) ^ 2 + 4) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  have h := largeSieve_characters_inv hQ M N (fun n ↦ (starRingEnd ℂ) (a n))
  simp only [RCLike.norm_conj] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun q hq ↦ ?_
  congr 1
  refine sum_congr rfl fun χ _ ↦ ?_
  congr 1
  have h1 : ∑ n ∈ range N, (starRingEnd ℂ) (a n) * χ⁻¹ (-((M + n : ℤ) : ZMod q)) =
      χ⁻¹ (-1) * (starRingEnd ℂ) (∑ n ∈ range N, a n * χ ((M + n : ℤ) : ZMod q)) := by
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, ← MulChar.star_apply' χ, ← MulChar.star_apply' χ,
      show (-((M + n : ℤ) : ZMod q)) = -1 * ((M + n : ℤ) : ZMod q) by ring, map_mul, star_mul']
    simp only [RCLike.star_def]
    ring
  have h2 : ‖χ⁻¹ (-1 : ZMod q)‖ = 1 := by
    have : IsUnit (-1 : ZMod q) := isUnit_one.neg
    obtain ⟨u, hu⟩ := this
    rw [← hu]; exact χ⁻¹.unit_norm_eq_one u
  rw [h1, norm_mul, h2, one_mul, RCLike.norm_conj]

end ElliottHalberstam
