/-
Sections 7.2 and 8: the auxiliary scale (8), summation by parts at the cuts, and the rounding
error of the scaled comparison `V_{k,t}`.

* `scaledFloor_sub_lt`: `|V_{k,t} − V_k/t| < 2` when each of the four entries is divided by `t`
  and rounded down separately (Section 8).
* `hit_implies_gt`: a hit `4 ≤ V_{k,t}` gives `V_k > 2t` (Lemma 8.1, "every hit is genuine").
* `auxScale_mono`, `auxRatio_anti`, `auxRatio_succ_of_not_cut`: for the scale `S` of (8), `S`
  increases, `c = S/d` does not increase, and `c` changes only at a cut.
* `sum_by_parts_levels`, `sum_by_parts_cuts`, `exists_large_cut`: the summation by parts of the
  large-residual case of Lemma 7.2, `∑ h_f c(w_f) d_f = ∑_{cuts} (c(a) − c(a')) H_a` when
  `∑ h_f d_f = 0`, and the existence of a cut with a large partial sum.
-/
import Mathlib

namespace MinPlusLiu

open Finset

/-! ### Section 8: rounding each entry separately -/

/-- Section 8: with `V = P + Q − A − B` and `V_t` the same expression with each entry divided by
`t > 0` and rounded down separately, `|V_t − V/t| < 2`. -/
theorem scaledFloor_sub_lt (P Q A B t : ℝ) (ht : 0 < t) :
    |((⌊P / t⌋ + ⌊Q / t⌋ - ⌊A / t⌋ - ⌊B / t⌋ : ℤ) : ℝ) - (P + Q - A - B) / t| < 2 := by
  have e : (P + Q - A - B) / t = P / t + Q / t - A / t - B / t := by
    field_simp
  rw [e]
  push_cast
  have h1 := Int.floor_le (P / t)
  have h2 := Int.floor_le (Q / t)
  have h3 := Int.floor_le (A / t)
  have h4 := Int.floor_le (B / t)
  have h1' := Int.lt_floor_add_one (P / t)
  have h2' := Int.lt_floor_add_one (Q / t)
  have h3' := Int.lt_floor_add_one (A / t)
  have h4' := Int.lt_floor_add_one (B / t)
  rw [abs_lt]
  constructor <;> linarith

/-- Lemma 8.1: a hit, `4 ≤ V_{k,t}`, implies `V_k > 2t`; with `V_k` a strict improvement up to
the fitting error, every hit is genuine. -/
theorem hit_implies_gt (P Q A B t : ℝ) (ht : 0 < t)
    (hit : (4 : ℝ) ≤ ((⌊P / t⌋ + ⌊Q / t⌋ - ⌊A / t⌋ - ⌊B / t⌋ : ℤ) : ℝ)) :
    2 * t < P + Q - A - B := by
  have h := scaledFloor_sub_lt P Q A B t ht
  rw [abs_lt] at h
  have h2 : 2 < (P + Q - A - B) / t := by linarith [h.2]
  rwa [lt_div_iff₀ ht] at h2

/-! ### Section 7.2, (8): the auxiliary scale -/

/-- The auxiliary scale (8) on increasing survey values `d 0 < d 1 < ⋯`:
`S(d₀) = S₀` and `S(dᵢ₊₁)/S(dᵢ) = min(dᵢ₊₁/dᵢ, C)`. -/
noncomputable def auxScale (d : ℕ → ℝ) (S₀ C : ℝ) : ℕ → ℝ
  | 0 => S₀
  | i + 1 => auxScale d S₀ C i * min (d (i + 1) / d i) C

/-- The ratio `c(d) = S(d)/d` of (8). -/
noncomputable def auxRatio (d : ℕ → ℝ) (S₀ C : ℝ) (i : ℕ) : ℝ := auxScale d S₀ C i / d i

theorem auxScale_pos (d : ℕ → ℝ) (S₀ C : ℝ) (hd : ∀ i, 0 < d i) (hS : 0 < S₀) (hC : 0 < C) :
    ∀ i, 0 < auxScale d S₀ C i
  | 0 => hS
  | i + 1 => by
    simp only [auxScale]
    exact mul_pos (auxScale_pos d S₀ C hd hS hC i) (lt_min (div_pos (hd _) (hd _)) hC)

/-- (8): `S` increases along increasing survey values (with `C ≥ 1`). -/
theorem auxScale_mono (d : ℕ → ℝ) (S₀ C : ℝ) (hd : ∀ i, 0 < d i) (hmono : Monotone d)
    (hS : 0 < S₀) (hC : 1 ≤ C) : Monotone (auxScale d S₀ C) := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [auxScale]
  have hpos := auxScale_pos d S₀ C hd hS (by linarith) i
  have hr : 1 ≤ d (i + 1) / d i := by
    rw [le_div_iff₀ (hd i)]; simpa using hmono (Nat.le_succ i)
  have : 1 ≤ min (d (i + 1) / d i) C := le_min hr hC
  nlinarith

/-- (8): `c = S/d` does not increase. -/
theorem auxRatio_anti (d : ℕ → ℝ) (S₀ C : ℝ) (hd : ∀ i, 0 < d i) (hS : 0 < S₀) (hC : 0 < C) :
    Antitone (auxRatio d S₀ C) := by
  apply antitone_nat_of_succ_le
  intro i
  simp only [auxRatio, auxScale]
  have hpos := auxScale_pos d S₀ C hd hS hC i
  have hmin : min (d (i + 1) / d i) C ≤ d (i + 1) / d i := min_le_left _ _
  rw [div_le_div_iff₀ (hd _) (hd _)]
  have h1 : auxScale d S₀ C i * min (d (i + 1) / d i) C * d i
      ≤ auxScale d S₀ C i * (d (i + 1) / d i) * d i := by
    gcongr
    exact (hd i).le
  calc auxScale d S₀ C i * min (d (i + 1) / d i) C * d i
      ≤ auxScale d S₀ C i * (d (i + 1) / d i) * d i := h1
    _ = auxScale d S₀ C i * d (i + 1) := by field_simp [(hd i).ne']

/-- (8): `c` changes only at a cut, a strictly clipped transition `dᵢ₊₁/dᵢ > C`. -/
theorem auxRatio_succ_of_not_cut (d : ℕ → ℝ) (S₀ C : ℝ) (hd : ∀ i, 0 < d i) (i : ℕ)
    (h : d (i + 1) / d i ≤ C) : auxRatio d S₀ C (i + 1) = auxRatio d S₀ C i := by
  simp only [auxRatio, auxScale, min_eq_left h]
  field_simp [(hd i).ne', (hd (i + 1)).ne']

/-! ### Section 7.2: summation by parts at the cuts -/

/-- Abel summation over weight levels. Rows `f` sit at levels `ℓ f ≤ m` (the sorted distinct
weights), `x f = h_f d_f`, and `c` is the value of the ratio at each level. With
`H i = ∑_{ℓ f ≤ i} x f`,
`∑_f x f · c(ℓ f) = ∑_{i<m} (c i − c (i+1)) H i + c m · ∑_f x f`. -/
theorem sum_by_parts_levels {ι : Type*} (F : Finset ι) (ℓ : ι → ℕ) (m : ℕ)
    (hℓ : ∀ f ∈ F, ℓ f ≤ m) (x : ι → ℝ) (c : ℕ → ℝ) :
    ∑ f ∈ F, x f * c (ℓ f) =
      ∑ i ∈ range m, (c i - c (i + 1)) * ∑ f ∈ F with ℓ f ≤ i, x f
        + c m * ∑ f ∈ F, x f := by
  -- telescoping: `c (ℓ f) = c m + ∑_{ℓ f ≤ i < m} (c i − c (i+1))`
  have tele : ∀ f ∈ F, c (ℓ f) = c m + ∑ i ∈ range m with ℓ f ≤ i, (c i - c (i + 1)) := by
    intro f hf
    have hle := hℓ f hf
    have : (range m).filter (fun i => ℓ f ≤ i) = Ico (ℓ f) m := by
      ext i; simp [Finset.mem_Ico]; omega
    rw [this, Finset.sum_Ico_eq_sum_range]
    have := Finset.sum_range_sub (fun j => -c (ℓ f + j)) (m - ℓ f)
    simp only [Nat.add_sub_cancel' hle] at this
    have e : ∀ j, -c (ℓ f + (j + 1)) - -c (ℓ f + j) = c (ℓ f + j) - c (ℓ f + j + 1) := by
      intro j; ring_nf
    simp only [e] at this
    rw [this]; simp
  calc ∑ f ∈ F, x f * c (ℓ f)
      = ∑ f ∈ F, (x f * c m + ∑ i ∈ range m, if ℓ f ≤ i then x f * (c i - c (i + 1)) else 0) := by
        apply Finset.sum_congr rfl
        intro f hf
        rw [tele f hf, mul_add, Finset.sum_filter, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> simp
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul, add_comm, mul_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        split_ifs <;> ring

/-- Lemma 7.2, large residual: when `∑ h_f d_f = 0`, only the cuts (levels where `c` changes)
contribute: `∑_f x f c(ℓ f) = ∑_{cuts i} (c i − c (i+1)) H i`. -/
theorem sum_by_parts_cuts {ι : Type*} (F : Finset ι) (ℓ : ι → ℕ) (m : ℕ)
    (hℓ : ∀ f ∈ F, ℓ f ≤ m) (x : ι → ℝ) (c : ℕ → ℝ) (hzero : ∑ f ∈ F, x f = 0) :
    ∑ f ∈ F, x f * c (ℓ f) =
      ∑ i ∈ range m with c i ≠ c (i + 1), (c i - c (i + 1)) * ∑ f ∈ F with ℓ f ≤ i, x f := by
  rw [sum_by_parts_levels F ℓ m hℓ x c, hzero, mul_zero, add_zero, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · rfl
  · push Not at h; rw [h, sub_self, zero_mul]

/-- Lemma 7.2, "some cut has a large partial sum": if the weighted sum has size at least `η > 0`
and there are at most `K` cuts, then some cut `i` has `|c i − c (i+1)| · |H i| ≥ η / K`. -/
theorem exists_large_cut {ι : Type*} (F : Finset ι) (ℓ : ι → ℕ) (m : ℕ)
    (hℓ : ∀ f ∈ F, ℓ f ≤ m) (x : ι → ℝ) (c : ℕ → ℝ) (hzero : ∑ f ∈ F, x f = 0) (η : ℝ)
    (hη0 : 0 < η) (hη : η ≤ |∑ f ∈ F, x f * c (ℓ f)|) (K : ℕ)
    (hcuts : ((range m).filter (fun i => c i ≠ c (i + 1))).card ≤ K) :
    ∃ i < m, c i ≠ c (i + 1) ∧
      η / K ≤ |c i - c (i + 1)| * |∑ f ∈ F with ℓ f ≤ i, x f| := by
  rw [sum_by_parts_cuts F ℓ m hℓ x c hzero] at hη
  set T := (range m).filter (fun i => c i ≠ c (i + 1)) with hTdef
  by_contra hne
  push Not at hne
  have hlt : ∀ i ∈ T, |(c i - c (i + 1)) * ∑ f ∈ F with ℓ f ≤ i, x f| < η / K := by
    intro i hi
    rw [hTdef, Finset.mem_filter, Finset.mem_range] at hi
    rw [abs_mul]; exact hne i hi.1 hi.2
  rcases Finset.eq_empty_or_nonempty T with hT | hT
  · rw [hT, Finset.sum_empty, abs_zero] at hη; linarith
  · have hK : 0 < K := lt_of_lt_of_le (Finset.card_pos.mpr hT) hcuts
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have h1 := Finset.abs_sum_le_sum_abs (fun i => (c i - c (i + 1)) * ∑ f ∈ F with ℓ f ≤ i, x f) T
    have h2 := Finset.sum_lt_sum_of_nonempty hT hlt
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (T.card : ℝ) * (η / K) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ hKpos]
      have : (T.card : ℝ) ≤ K := by exact_mod_cast hcuts
      nlinarith
    linarith

end MinPlusLiu
