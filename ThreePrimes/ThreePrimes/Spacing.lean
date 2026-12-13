/-
Sums of `min(Y, 1/‖αh‖)` over intervals, for `α` close to a rational `a/q`.
-/
import ThreePrimes.CircleMethod
import ElliottHalberstam.LargeSieve

/-!
# Sums of `min(Y, 1/‖αh‖)`

Write `‖x‖` for the distance from `x` to the nearest integer (`distInt`).  The basic lemma
behind Vinogradov's minor-arc bound is

`∑_{A < h ≤ A + K} min(Y, 1/‖αh‖) ≤ (4K/q + 1)(2Y + 4q(1 + log 2q))`

when `|α − a/q| ≤ 1/q²` with `(a, q) = 1` and `q ≥ 2` (`sum_min_Ioc_le`).  It is stated for any `g(h) ≥ 0` with `g(h) ≤ Y` and `g(h) ‖αh‖ ≤ 1`,
so that `‖αh‖ = 0` needs no special case.  The proof:

* `sum_min_spaced_le`: if points `x_r` are `δ`-separated modulo `1`, then
  `∑_r min(Y, 1/‖x_r‖) ≤ 2Y + (2/δ)(1 + log(1/δ))`, since each shell
  `jδ ≤ ‖x‖ < (j+1)δ` holds at most two of them;
* `le_distInt_mul`: `‖αd‖ ≥ 1/(2q)` for `0 < |d| ≤ q/2`, so the points `αh` for `h` in a
  block of `⌊q/2⌋` consecutive integers are `1/(2q)`-separated (`sum_min_block_le`);
* an interval of length `K` is covered by `K/⌊q/2⌋ + 1` blocks.
-/

open Finset ElliottHalberstam

namespace ThreePrimes

/-- `∑_{j ≤ J} 1/j ≤ 1 + log J`. -/
theorem sum_inv_le_one_add_log (J : ℕ) : ∑ j ∈ Icc 1 J, (1 : ℝ) / j ≤ 1 + Real.log J := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  induction J, hJ using Nat.le_induction with
  | base => simp
  | succ J hJ ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
    have hlog : Real.log ((J : ℝ) / (J + 1)) ≤ (J : ℝ) / (J + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hJ0.ne' (by positivity)] at hlog
    have e : (J : ℝ) / (J + 1) - 1 = -(1 / (J + 1)) := by field_simp; ring
    push_cast
    linarith

/-- **Spaced points.** If the `x_r` are `δ`-separated modulo `1`, with `0 < δ ≤ 1`, then
`∑_r min(Y, 1/‖x_r‖) ≤ 2Y + (2/δ)(1 + log(1/δ))`. -/
theorem sum_min_spaced_le {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (s : Finset ι) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (x r - x r')) {Y : ℝ} (hY : 0 ≤ Y)
    (g : ι → ℝ) (hgY : ∀ r ∈ s, g r ≤ Y) (hgd : ∀ r ∈ s, g r * distInt (x r) ≤ 1) :
    ∑ r ∈ s, g r ≤ 2 * Y + 2 / δ * (1 + Real.log (1 / δ)) := by
  set t : ι → ℝ := fun r ↦ x r - round (x r) with ht
  set j : ι → ℕ := fun r ↦ ⌊distInt (x r) / δ⌋₊ with hj
  set J : ℕ := ⌊1 / (2 * δ)⌋₊ with hJ
  have hjle : ∀ r, (j r : ℝ) * δ ≤ distInt (x r) := fun r ↦ by
    have := Nat.floor_le (div_nonneg (distInt_nonneg (x r)) hδ.le)
    rwa [le_div_iff₀ hδ] at this
  have hjlt : ∀ r, distInt (x r) < ((j r : ℝ) + 1) * δ := fun r ↦ by
    have := Nat.lt_floor_add_one (distInt (x r) / δ)
    rwa [div_lt_iff₀ hδ] at this
  have hjJ : ∀ r, j r ≤ J := fun r ↦ Nat.floor_le_floor (by
    rw [div_le_div_iff₀ hδ (by positivity)]
    have := distInt_le_half (x r)
    nlinarith)
  set φ : ι → ℕ × Bool := fun r ↦ (j r, decide (0 ≤ t r)) with hφ
  have hinj : Set.InjOn φ (s : Set ι) := by
    intro r hr r' hr' h
    rw [mem_coe] at hr hr'
    simp only [hφ, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨hjj, hsign⟩ := h
    by_contra hne
    have h1 := hsep r hr r' hr' hne
    have h2 := distInt_le_abs_sub_intCast (x r - x r') (round (x r) - round (x r'))
    have e : x r - x r' - ((round (x r) - round (x r') : ℤ) : ℝ) = t r - t r' := by
      simp only [ht]; push_cast; ring
    rw [e] at h2
    have a1 := hjle r
    have a2 := hjlt r
    have b1 := hjle r'
    have b2 := hjlt r'
    have hjj' : (j r : ℝ) = j r' := by exact_mod_cast hjj
    rw [hjj'] at a1 a2
    have d1 : distInt (x r) = |t r| := rfl
    have d2 : distInt (x r') = |t r'| := rfl
    rw [d1] at a1 a2
    rw [d2] at b1 b2
    have hlt : |t r - t r'| < δ := by
      by_cases hs : 0 ≤ t r
      · have hs' := hsign.1 hs
        rw [abs_of_nonneg hs] at a1 a2
        rw [abs_of_nonneg hs'] at b1 b2
        rw [abs_sub_lt_iff]; constructor <;> linarith
      · have hs' : ¬ 0 ≤ t r' := fun h ↦ hs (hsign.2 h)
        rw [abs_of_neg (not_le.1 hs)] at a1 a2
        rw [abs_of_neg (not_le.1 hs')] at b1 b2
        rw [abs_sub_lt_iff]; constructor <;> linarith
    linarith
  -- split into the innermost shell and the rest
  rw [← sum_filter_add_sum_filter_not s (fun r ↦ j r = 0)]
  have h0 : ∑ r ∈ s.filter (fun r ↦ j r = 0), g r ≤ 2 * Y := by
    have hcard : (s.filter (fun r ↦ j r = 0)).card ≤ 2 := by
      have := card_le_card_of_injOn φ (s := s.filter (fun r ↦ j r = 0))
        (t := {0} ×ˢ (univ : Finset Bool))
        (fun r hr ↦ by
          have hr' := (mem_filter.1 hr).2
          simp [φ, hr', le_or_gt])
        (hinj.mono (fun r hr ↦ (mem_filter.1 (mem_coe.1 hr)).1))
      simpa using this
    calc ∑ r ∈ s.filter (fun r ↦ j r = 0), g r
        ≤ ∑ _r ∈ s.filter (fun r ↦ j r = 0), Y := sum_le_sum fun r hr ↦ hgY r (mem_filter.1 hr).1
      _ = (s.filter (fun r ↦ j r = 0)).card * Y := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * Y := by
          apply mul_le_mul_of_nonneg_right _ hY
          exact_mod_cast hcard
  have h1 : ∑ r ∈ s.filter (fun r ↦ ¬ j r = 0), g r ≤
      2 / δ * ∑ k ∈ Icc 1 J, (1 : ℝ) / k := by
    have hinj' : Set.InjOn φ (s.filter (fun r ↦ ¬ j r = 0) : Set ι) :=
      hinj.mono (fun r hr ↦ (mem_filter.1 (mem_coe.1 hr)).1)
    calc ∑ r ∈ s.filter (fun r ↦ ¬ j r = 0), g r
        ≤ ∑ r ∈ s.filter (fun r ↦ ¬ j r = 0), 1 / ((j r : ℝ) * δ) := by
          refine sum_le_sum fun r hr ↦ ?_
          simp only [mem_filter] at hr
          have hj1 : (1 : ℝ) ≤ j r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hr.2
          have hpos : 0 < (j r : ℝ) * δ := by positivity
          have hd : 0 < distInt (x r) := lt_of_lt_of_le hpos (hjle r)
          have : g r ≤ 1 / distInt (x r) := by rw [le_div_iff₀ hd]; exact hgd r hr.1
          exact this.trans (one_div_le_one_div_of_le hpos (hjle r))
      _ = ∑ p ∈ (s.filter (fun r ↦ ¬ j r = 0)).image φ, 1 / ((p.1 : ℝ) * δ) :=
          (sum_image (f := fun p : ℕ × Bool ↦ 1 / ((p.1 : ℝ) * δ)) hinj').symm
      _ ≤ ∑ p ∈ Icc 1 J ×ˢ (univ : Finset Bool), 1 / ((p.1 : ℝ) * δ) := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun _ _ _ ↦ by positivity
          obtain ⟨r, hr, rfl⟩ := mem_image.1 hp
          simp only [mem_filter] at hr
          exact mem_product.2 ⟨mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hr.2, hjJ r⟩, mem_univ _⟩
      _ = 2 / δ * ∑ k ∈ Icc 1 J, (1 : ℝ) / k := by
          rw [sum_product, mul_sum]
          refine sum_congr rfl fun k hk ↦ ?_
          have hk0 : (0 : ℝ) < k := by exact_mod_cast (mem_Icc.1 hk).1
          simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
          field_simp
          ring
  have hlog : ∑ k ∈ Icc 1 J, (1 : ℝ) / k ≤ 1 + Real.log (1 / δ) := by
    have hl0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    rcases Nat.eq_zero_or_pos J with hJ0 | hJ0
    · rw [hJ0]; simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, sum_empty]
      linarith
    · refine (sum_inv_le_one_add_log J).trans ?_
      have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ0
      have : (J : ℝ) ≤ 1 / δ := by
        refine (Nat.floor_le (by positivity)).trans ?_
        rw [div_le_div_iff₀ (by positivity) hδ]
        linarith
      linarith [Real.log_le_log (by linarith) this]
  have h2 : 2 / δ * ∑ k ∈ Icc 1 J, (1 : ℝ) / k ≤ 2 / δ * (1 + Real.log (1 / δ)) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  linarith

/-- **Points near `a/q`.** If `|α − a/q| ≤ 1/q²` with `(a, q) = 1`, then `‖αd‖ ≥ 1/(2q)` for
`0 < |d| ≤ q/2`. -/
theorem le_distInt_mul {α : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {d : ℤ} (hd0 : d ≠ 0) (hdq : 2 * |d| ≤ q) :
    1 / (2 * q) ≤ distInt (α * d) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set z := round (α * d)
  have hne : a * d - z * q ≠ 0 := by
    intro h
    have hdvd : (q : ℤ) ∣ a * d := ⟨z, by linarith⟩
    have hqd : (q : ℤ) ∣ d := hcop.symm.dvd_of_dvd_mul_left hdvd
    have := Int.le_of_dvd (abs_pos.2 hd0) ((dvd_abs _ _).2 hqd)
    have : (0 : ℤ) < |d| := abs_pos.2 hd0
    omega
  have h1 : (1 : ℝ) ≤ |((a * d - z * q : ℤ) : ℝ)| := by
    have := Int.one_le_abs hne
    exact_mod_cast this
  have h2 : (1 : ℝ) / q ≤ |(a : ℝ) * d / q - z| := by
    have e : (a : ℝ) * d / q - z = ((a * d - z * q : ℤ) : ℝ) / q := by
      push_cast; field_simp
    rw [e, abs_div, abs_of_pos hq0]
    exact div_le_div_of_nonneg_right h1 hq0.le
  have hd' : 2 * |(d : ℝ)| ≤ q := by exact_mod_cast hdq
  have h3 : |α * d - (a : ℝ) * d / q| ≤ 1 / (2 * q) := by
    have e : α * d - (a : ℝ) * d / q = (α - a / q) * d := by ring
    rw [e, abs_mul]
    calc |α - a / q| * |(d : ℝ)| ≤ 1 / (q : ℝ) ^ 2 * (q / 2) :=
          mul_le_mul hα (by linarith) (abs_nonneg _) (by positivity)
      _ = 1 / (2 * q) := by field_simp
  have h4 : distInt (α * d) = |α * d - z| := rfl
  rw [h4]
  have : |(a : ℝ) * d / q - z| ≤ |α * d - z| + |α * d - (a : ℝ) * d / q| := by
    calc |(a : ℝ) * d / q - z| = |(α * d - z) - (α * d - (a : ℝ) * d / q)| := by ring_nf
      _ ≤ |α * d - z| + |α * d - (a : ℝ) * d / q| := abs_sub _ _
  have : (1 : ℝ) / q = 1 / (2 * q) + 1 / (2 * q) := by field_simp; ring
  linarith

/-- One block of `⌊q/2⌋` consecutive integers. -/
theorem sum_min_block_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {Y : ℝ} (hY : 0 ≤ Y) (g : ℤ → ℝ)
    (hgY : ∀ h, g h ≤ Y) (hgd : ∀ h, g h * distInt (α * h) ≤ 1) (B : ℤ) (t : Finset ℤ)
    (ht : t ⊆ Ioc B (B + (q / 2 : ℕ))) :
    ∑ h ∈ t, g h ≤ 2 * Y + 4 * q * (1 + Real.log (2 * q)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hδ : (0 : ℝ) < 1 / (2 * q) := by positivity
  have hδ1 : 1 / (2 * (q : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hsep : ∀ h ∈ t, ∀ h' ∈ t, h ≠ h' → 1 / (2 * q) ≤ distInt (α * h - α * h') := by
    intro h hh h' hh' hne
    have hb := ht hh
    have hb' := ht hh'
    simp only [mem_Ioc] at hb hb'
    have hdq : 2 * |h - h'| ≤ q := by
      have : (2 : ℤ) * ((q / 2 : ℕ) : ℤ) ≤ q := by
        have := Nat.mul_div_le q 2
        omega
      rcases abs_cases (h - h') with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega
    have := le_distInt_mul (by omega) hcop hα (sub_ne_zero.2 hne) hdq
    rwa [show α * ((h - h' : ℤ) : ℝ) = α * h - α * h' by push_cast; ring] at this
  have := sum_min_spaced_le (fun h : ℤ ↦ α * h) t hδ hδ1 hsep hY g (fun h _ ↦ hgY h)
    (fun h _ ↦ hgd h)
  simp only [one_div_one_div] at this
  calc ∑ h ∈ t, g h
      ≤ 2 * Y + 2 / (1 / (2 * q)) * (1 + Real.log (2 * q)) := this
    _ = 2 * Y + 4 * q * (1 + Real.log (2 * q)) := by field_simp; ring

/-- `n` blocks of `⌊q/2⌋` consecutive integers. -/
theorem sum_min_blocks_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {Y : ℝ} (hY : 0 ≤ Y) (g : ℤ → ℝ)
    (hgY : ∀ h, g h ≤ Y) (hgd : ∀ h, g h * distInt (α * h) ≤ 1) (A : ℤ) (n : ℕ) :
    ∑ h ∈ Ioc A (A + n * (q / 2 : ℕ)), g h ≤
      n * (2 * Y + 4 * q * (1 + Real.log (2 * q))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Ioc A (A + ((n + 1 : ℕ) : ℤ) * (q / 2 : ℕ)) =
        Ioc A (A + n * (q / 2 : ℕ)) ∪
          Ioc (A + n * (q / 2 : ℕ)) (A + n * (q / 2 : ℕ) + (q / 2 : ℕ)) := by
      rw [Finset.Ioc_union_Ioc_eq_Ioc]
      · congr 1; push_cast; ring
      · have : (0 : ℤ) ≤ n * (q / 2 : ℕ) := by positivity
        linarith
      · have : (0 : ℤ) ≤ (q / 2 : ℕ) := by positivity
        linarith
    have hdisj : Disjoint (Ioc A (A + n * (q / 2 : ℕ)))
        (Ioc (A + n * (q / 2 : ℕ)) (A + n * (q / 2 : ℕ) + (q / 2 : ℕ))) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_Ioc] at hx hx'
      linarith
    rw [hsplit, sum_union hdisj]
    have hb := sum_min_block_le hq hcop hα hY g hgY hgd (A + n * (q / 2 : ℕ))
      (Ioc (A + n * (q / 2 : ℕ)) (A + n * (q / 2 : ℕ) + (q / 2 : ℕ))) subset_rfl
    calc _ ≤ n * (2 * Y + 4 * q * (1 + Real.log (2 * q))) +
          (2 * Y + 4 * q * (1 + Real.log (2 * q))) := add_le_add ih hb
      _ = _ := by push_cast; ring

/-- **The basic lemma.** If `|α − a/q| ≤ 1/q²` with `(a, q) = 1` and `q ≥ 2`, then
`∑_{A < h ≤ A + K} min(Y, 1/‖αh‖) ≤ (4K/q + 1)(2Y + 4q(1 + log 2q))`. -/
theorem sum_min_Ioc_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {Y : ℝ} (hY : 0 ≤ Y) (g : ℤ → ℝ)
    (hg0 : ∀ h, 0 ≤ g h) (hgY : ∀ h, g h ≤ Y) (hgd : ∀ h, g h * distInt (α * h) ≤ 1)
    (A : ℤ) (K : ℕ) :
    ∑ h ∈ Ioc A (A + K), g h ≤
      (4 * K / q + 1) * (2 * Y + 4 * q * (1 + Real.log (2 * q))) := by
  set L := q / 2 with hL
  have hL1 : 1 ≤ L := by omega
  set n := K / L + 1
  have hKn : (K : ℤ) ≤ n * L := by
    have := Nat.lt_div_mul_add (a := K) (b := L) (by omega)
    push_cast [n]
    have : K ≤ (K / L + 1) * L := by nlinarith [Nat.div_add_mod K L, Nat.mod_lt K (by omega : 0 < L)]
    exact_mod_cast this
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hB : 0 ≤ 2 * Y + 4 * q * (1 + Real.log (2 * q)) := by
    have : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      linarith)
    positivity
  calc ∑ h ∈ Ioc A (A + K), g h
      ≤ ∑ h ∈ Ioc A (A + n * L), g h := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun h _ _ ↦ ?_
        · intro h hh
          simp only [mem_Ioc] at hh ⊢
          constructor <;> linarith
        · exact hg0 h
    _ ≤ n * (2 * Y + 4 * q * (1 + Real.log (2 * q))) :=
        sum_min_blocks_le hq hcop hα hY g hgY hgd A n
    _ ≤ (4 * K / q + 1) * (2 * Y + 4 * q * (1 + Real.log (2 * q))) := by
        apply mul_le_mul_of_nonneg_right _ hB
        have h1 : ((K / L : ℕ) : ℝ) ≤ (K : ℝ) / L := Nat.cast_div_le
        have h2 : (q : ℝ) ≤ 4 * L := by
          have : q ≤ 4 * L := by omega
          exact_mod_cast this
        have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
        have h3 : (K : ℝ) / L ≤ 4 * K / q := by
          rw [div_le_div_iff₀ hL0 hq0]
          have : (0 : ℝ) ≤ K := by positivity
          nlinarith
        push_cast [n]
        linarith

end ThreePrimes
