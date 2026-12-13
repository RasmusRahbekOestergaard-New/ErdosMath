/-
Major and minor arcs as sets of roots of unity.
-/
import ThreePrimes.CircleShift
import ThreePrimes.Vinogradov

/-!
# Major and minor arcs

Fix `M` (the number of roots of unity), `N`, the major-arc level `P` and the width `L`.  The
major arc around `a/q` (`1 ≤ q ≤ P`, `0 ≤ a < q`, `(a, q) = 1`) is

`arc(q, a) = {j < M : ‖j/M − a/q‖ ≤ L/N}`,

and the minor arcs are the remaining `j < M`.

* `arcs_disjoint`: the major arcs are pairwise disjoint when `2 L P² < N`;
* `sum_range_eq_minor_add_arcs`: so `∑_{j < M} = ∑_{minor} + ∑_{(q, a)} ∑_{arc(q, a)}`;
* `minor_approx`: on the minor arcs, Dirichlet's theorem gives `a/q` with `P < q ≤ N/L` and
  `|j/M − a/q| ≤ 1/q²`, which feeds Vinogradov's bound `norm_S_le`.
-/

open Finset ArithmeticFunction ElliottHalberstam
open scoped Classical

namespace ThreePrimes

/-- Index set of the major arcs: `1 ≤ q ≤ P`, `0 ≤ a < q`, `(a, q) = 1`. -/
def arcIdx (P : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 P).sigma fun q ↦ (range q).filter fun a ↦ Nat.Coprime a q

/-- The major arc around `a/q`, as a set of `j < M`. -/
noncomputable def arc (M N L : ℕ) (x : Σ _ : ℕ, ℕ) : Finset ℕ :=
  (range M).filter fun j ↦ distInt ((j : ℝ) / M - (x.2 : ℝ) / x.1) ≤ (L : ℝ) / N

/-- The minor arcs. -/
noncomputable def minor (M N L P : ℕ) : Finset ℕ :=
  (range M).filter fun j ↦ ∀ x ∈ arcIdx P, j ∉ arc M N L x

theorem mem_arcIdx {P : ℕ} {x : Σ _ : ℕ, ℕ} :
    x ∈ arcIdx P ↔ 1 ≤ x.1 ∧ x.1 ≤ P ∧ x.2 < x.1 ∧ Nat.Coprime x.2 x.1 := by
  simp [arcIdx, and_assoc]

theorem card_arcIdx_le (P : ℕ) : (#(arcIdx P) : ℝ) ≤ (P : ℝ) ^ 2 := by
  have : #(arcIdx P) ≤ P * P := by
    rw [arcIdx, card_sigma]
    calc ∑ q ∈ Icc 1 P, #((range q).filter fun a ↦ Nat.Coprime a q)
        ≤ ∑ q ∈ Icc 1 P, P := sum_le_sum fun q hq ↦
          (card_filter_le _ _).trans (by rw [card_range]; exact (mem_Icc.1 hq).2)
      _ = P * P := by simp
  rw [sq]; exact_mod_cast this

theorem distInt_sub_le (x y : ℝ) : distInt (x - y) ≤ distInt x + distInt y := by
  calc distInt (x - y) ≤ |x - y - ((round x - round y : ℤ) : ℝ)| :=
        distInt_le_abs_sub_intCast _ _
    _ = |(x - round x) - (y - round y)| := by push_cast; ring_nf
    _ ≤ |x - round x| + |y - round y| := abs_sub _ _
    _ = distInt x + distInt y := rfl

theorem distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  have h := distInt_sub_le 0 x
  have h' := distInt_sub_le 0 (-x)
  have h0 : distInt 0 = 0 := by simp [distInt]
  simp only [zero_sub, neg_neg, h0, zero_add] at h h'
  linarith

/-- `‖m/n‖ ≥ 1/n` when `n ∤ m`. -/
theorem one_div_le_distInt {n : ℕ} (hn : 0 < n) {m : ℤ} (hm : ¬ (n : ℤ) ∣ m) :
    1 / (n : ℝ) ≤ distInt ((m : ℝ) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold distInt
  set r := round ((m : ℝ) / n)
  have hne : m - r * n ≠ 0 := by
    intro h; exact hm ⟨r, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((m - r * n : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have : (m : ℝ) / n - r = ((m - r * n : ℤ) : ℝ) / n := by
    push_cast; field_simp
  rw [this, abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right h1 hn'.le

/-- Distinct reduced fractions with denominators at most `P` are `1/P²` apart. -/
theorem distInt_frac_sub_ge {P : ℕ} {x y : Σ _ : ℕ, ℕ} (hx : x ∈ arcIdx P) (hy : y ∈ arcIdx P)
    (hxy : x ≠ y) : 1 / (P : ℝ) ^ 2 ≤ distInt ((x.2 : ℝ) / x.1 - (y.2 : ℝ) / y.1) := by
  obtain ⟨q, a⟩ := x
  obtain ⟨q', a'⟩ := y
  rw [mem_arcIdx] at hx hy
  simp only at hx hy ⊢
  obtain ⟨hq1, hqP, haq, hcop⟩ := hx
  obtain ⟨hq1', hqP', haq', hcop'⟩ := hy
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  have heq : (a : ℝ) / q - (a' : ℝ) / q' = (((a * q' - a' * q : ℤ)) : ℝ) / ((q * q' : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [heq]
  have hndvd : ¬ ((q * q' : ℕ) : ℤ) ∣ (a * q' - a' * q : ℤ) := by
    intro hd
    push_cast at hd
    have hc : IsCoprime (a : ℤ) q := Nat.isCoprime_iff_coprime.2 hcop
    have hc' : IsCoprime (a' : ℤ) q' := Nat.isCoprime_iff_coprime.2 hcop'
    -- `q ∣ a q'`, hence `q ∣ q'`; symmetrically `q' ∣ q`
    have h1 : (q : ℤ) ∣ a * q' := by
      have : (q : ℤ) ∣ a * q' - a' * q := dvd_trans (dvd_mul_right _ _) hd
      have h2 : (q : ℤ) ∣ a' * q := dvd_mul_left _ _
      simpa using dvd_add this h2
    have h2 : (q' : ℤ) ∣ a' * q := by
      have : (q' : ℤ) ∣ a * q' - a' * q := dvd_trans (dvd_mul_left _ _) hd
      have h2 : (q' : ℤ) ∣ a * q' := dvd_mul_left _ _
      have := dvd_sub h2 this
      simpa using this
    have hqq' : (q : ℤ) ∣ q' := hc.symm.dvd_of_dvd_mul_left h1
    have hq'q : (q' : ℤ) ∣ q := hc'.symm.dvd_of_dvd_mul_left h2
    have hqeq : q = q' := by
      have := Int.dvd_antisymm (by positivity) (by positivity) hqq' hq'q
      exact_mod_cast this
    subst hqeq
    -- now `q² ∣ (a − a') q`, so `q ∣ a − a'`
    have h3 : (q : ℤ) ∣ (a : ℤ) - a' := by
      have : ((q : ℤ) * q) ∣ ((a : ℤ) - a') * q := by
        have : (a : ℤ) * q - a' * q = ((a : ℤ) - a') * q := by ring
        rwa [← this]
      exact (mul_dvd_mul_iff_right (by positivity : (q : ℤ) ≠ 0)).1 this
    have haa : a = a' := by
      have := Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd h3 (by
        rw [abs_lt]; constructor <;> omega))
      exact_mod_cast this
    exact hxy (by rw [haa])
  have hpos : 0 < q * q' := Nat.mul_pos hq1 hq1'
  refine le_trans ?_ (one_div_le_distInt hpos hndvd)
  have : ((q * q' : ℕ) : ℝ) ≤ (P : ℝ) ^ 2 := by
    push_cast; rw [sq]
    exact mul_le_mul (by exact_mod_cast hqP) (by exact_mod_cast hqP') hq0'.le (by positivity)
  exact one_div_le_one_div_of_le (by positivity) this

/-- The major arcs are disjoint when `2 L P² < N`. -/
theorem arcs_disjoint {M N L P : ℕ} (hP : 1 ≤ P) (hLP : 2 * L * P ^ 2 < N) :
    (arcIdx P : Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint (arc M N L) := by
  intro x hx y hy hxy
  rw [Function.onFun, Finset.disjoint_left]
  intro j hjx hjy
  simp only [arc, mem_filter] at hjx hjy
  have h := distInt_sub_le ((j : ℝ) / M - (y.2 : ℝ) / y.1) ((j : ℝ) / M - (x.2 : ℝ) / x.1)
  have hsub : ((j : ℝ) / M - (y.2 : ℝ) / y.1) - ((j : ℝ) / M - (x.2 : ℝ) / x.1) =
      (x.2 : ℝ) / x.1 - (y.2 : ℝ) / y.1 := by ring
  rw [hsub] at h
  have hge := distInt_frac_sub_ge hx hy hxy
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hLP' : 2 * (L : ℝ) * P ^ 2 < N := by exact_mod_cast hLP
  have : 1 / (P : ℝ) ^ 2 ≤ 2 * ((L : ℝ) / N) := by linarith [hjx.2, hjy.2]
  rw [div_le_iff₀ (by positivity)] at this
  have : 1 ≤ 2 * L * P ^ 2 / (N : ℝ) := by
    calc (1 : ℝ) ≤ 2 * (L / N) * P ^ 2 := this
      _ = 2 * L * P ^ 2 / N := by ring
  rw [le_div_iff₀ hN] at this
  linarith

/-- **Decomposition** of a sum over `j < M` into minor and major arcs. -/
theorem sum_range_eq_minor_add_arcs {M N L P : ℕ} (hP : 1 ≤ P) (hLP : 2 * L * P ^ 2 < N)
    (g : ℕ → ℂ) :
    ∑ j ∈ range M, g j = ∑ j ∈ minor M N L P, g j + ∑ x ∈ arcIdx P, ∑ j ∈ arc M N L x, g j := by
  rw [← sum_filter_not_add_sum_filter (range M) (fun j ↦ ∃ x ∈ arcIdx P, j ∈ arc M N L x)]
  congr 1
  · refine sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [minor, mem_filter, not_exists, not_and]
  · rw [← sum_biUnion (arcs_disjoint hP hLP)]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [mem_filter, mem_range, mem_biUnion]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨x, hx, hj⟩
      exact ⟨(mem_range.1 (mem_filter.1 hj).1), x, hx, hj⟩

/-- **Minor arcs**: a point off the major arcs has a rational approximation `a/q` with
`P < q`, `qL ≤ N` and `|j/M − a/q| ≤ 1/q²`. -/
theorem minor_approx {M N L P j : ℕ} (hj : j ∈ minor M N L P) (hL : 1 ≤ L) (hLN : L ≤ N) :
    ∃ a : ℤ, ∃ q : ℕ, P < q ∧ q * L ≤ N ∧ IsCoprime a q ∧
      |(j : ℝ) / M - a / q| ≤ 1 / (q : ℝ) ^ 2 := by
  set Q := N / L
  have hQ : 0 < Q := Nat.div_pos hLN (by omega)
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le ((j : ℝ) / M) hQ
  have hd0 : 0 < r.den := r.den_pos
  have hd0' : (0 : ℝ) < r.den := by exact_mod_cast hd0
  have hQ1 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  have hrcast : ((r : ℚ) : ℝ) = (r.num : ℝ) / r.den := by
    rw [Rat.cast_def]
  have hcop : IsCoprime r.num (r.den : ℤ) := Rat.isCoprime_num_den r
  by_cases hdP : r.den ≤ P
  · exfalso
    set b := r.num % (r.den : ℤ)
    have hb0 : 0 ≤ b := Int.emod_nonneg _ (by exact_mod_cast hd0.ne')
    have hblt : b < r.den := Int.emod_lt_of_pos _ (by exact_mod_cast hd0)
    have hbdef : b = r.num + r.den * (-(r.num / r.den)) := by
      simp only [b]; rw [Int.emod_def]; ring
    have hbcop : IsCoprime b (r.den : ℤ) := by
      rw [hbdef]; exact hcop.add_mul_left_left _
    have hbnat : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb0
    have hmem : (⟨r.den, b.toNat⟩ : Σ _ : ℕ, ℕ) ∈ arcIdx P := by
      rw [mem_arcIdx]
      refine ⟨hd0, hdP, ?_, ?_⟩
      · show b.toNat < r.den; omega
      · show Nat.Coprime b.toNat r.den
        rw [← Nat.isCoprime_iff_coprime, hbnat]; exact hbcop
    have hjmem : j ∈ arc M N L ⟨r.den, b.toNat⟩ := by
      simp only [arc, mem_filter]
      refine ⟨(mem_filter.1 hj).1, ?_⟩
      have hbr : ((b.toNat : ℕ) : ℝ) = (b : ℝ) := by exact_mod_cast hbnat
      rw [hbr]
      have hnum : (r.num : ℝ) = b + r.den * ((r.num / r.den : ℤ) : ℝ) := by
        have := Int.emod_add_mul_ediv r.num r.den
        have : (r.num : ℝ) = ((b + r.den * (r.num / r.den) : ℤ) : ℝ) := by
          rw [this]
        rw [this]; push_cast; ring
      calc distInt ((j : ℝ) / M - b / r.den)
          ≤ |(j : ℝ) / M - b / r.den - ((r.num / r.den : ℤ) : ℝ)| :=
            distInt_le_abs_sub_intCast _ _
        _ = |(j : ℝ) / M - r| := by
            rw [hrcast, hnum]; congr 1; field_simp; ring
        _ ≤ 1 / ((Q + 1) * r.den) := hr
        _ ≤ 1 / (Q + 1) := by
            apply one_div_le_one_div_of_le hQ1
            have : (1 : ℝ) ≤ r.den := by exact_mod_cast hd0
            nlinarith
        _ ≤ L / N := by
            have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
            have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
            rw [div_le_div_iff₀ hQ1 hN0, one_mul]
            have := Nat.lt_div_mul_add (a := N) (show 0 < L by omega)
            have : (N : ℝ) < Q * L + L := by exact_mod_cast this
            linarith
    exact (mem_filter.1 hj).2 _ hmem hjmem
  · refine ⟨r.num, r.den, by omega, ?_, hcop, ?_⟩
    · exact (Nat.le_div_iff_mul_le (by omega)).1 hden
    · rw [← hrcast]
      refine hr.trans ?_
      rw [sq]
      apply one_div_le_one_div_of_le (by positivity)
      have : (r.den : ℝ) ≤ Q := by exact_mod_cast hden
      nlinarith

end ThreePrimes
