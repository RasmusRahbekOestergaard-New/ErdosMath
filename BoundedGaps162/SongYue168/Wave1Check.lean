import Mathlib
open Filter

namespace SongYue168

/-- Admissible 37-tuple (for the general Lemma 3.703). -/
theorem two_prime_shifts_of_admissible (H : Finset ℕ) (hcard : H.card = 37)
    (hadm : ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ h ∈ H, h % p ≠ r) :
    ∀ᶠ x : ℕ in atTop, ∃ n : ℕ, x ≤ n ∧ n < 2 * x ∧
      ∃ a ∈ H, ∃ b ∈ H, a < b ∧ Nat.Prime (n + a) ∧ Nat.Prime (n + b) := by sorry

theorem tuple_admissible (p : ℕ) (hp : p.Prime) :
    ∃ r : ℕ, r < p ∧ ∀ h ∈ ({0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 68, 72,
        78, 86, 90, 96, 98, 102, 110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158, 162,
        168} : Finset ℕ), h % p ≠ r := by
  by_cases hlarge : 37 < p
  · set H : Finset ℕ := {0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 68, 72,
        78, 86, 90, 96, 98, 102, 110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158, 162, 168}
    have hc : H.card = 37 := by decide
    have hlt : (H.image (· % p)).card < (Finset.range p).card := by
      rw [Finset.card_range]
      exact lt_of_le_of_lt Finset.card_image_le (by rw [hc]; exact hlarge)
    obtain ⟨a, ha, hna⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨a, Finset.mem_range.mp ha, fun h hh hEq => hna (Finset.mem_image.mpr ⟨h, hh, hEq⟩)⟩
  · have h2 := hp.two_le
    interval_cases p <;> first | (exfalso; revert hp; decide) | decide

theorem two_hits :
    ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧
      ∃ a ∈ ({0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 68, 72, 78, 86, 90, 96,
        98, 102, 110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158, 162, 168} : Finset ℕ),
      ∃ b ∈ ({0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 68, 72, 78, 86, 90, 96,
        98, 102, 110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158, 162, 168} : Finset ℕ),
      a < b ∧ Nat.Prime (n + a) ∧ Nat.Prime (n + b) := by
  intro B
  obtain ⟨x, hx, hB⟩ := ((two_prime_shifts_of_admissible _ (by decide) tuple_admissible).and
    (eventually_ge_atTop B)).exists
  obtain ⟨n, hxn, -, rest⟩ := hx
  exact ⟨n, le_trans hB hxn, rest⟩

theorem gap_of_two_hits (h : ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧
      ∃ a ∈ ({0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 68, 72, 78, 86, 90, 96,
        98, 102, 110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158, 162, 168} : Finset ℕ),
      ∃ b ∈ ({0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 68, 72, 78, 86, 90, 96,
        98, 102, 110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158, 162, 168} : Finset ℕ),
      a < b ∧ Nat.Prime (n + a) ∧ Nat.Prime (n + b)) :
    liminf (fun n : ℕ =>
      (Nat.nth Nat.Prime (n + 1) : EReal) -
      (Nat.nth Nat.Prime n : EReal)) atTop ≤ 168 := by
  have hfreq : ∃ᶠ m in atTop, Nat.nth Nat.Prime (m + 1) ≤ Nat.nth Nat.Prime m + 168 := by
    rw [Filter.frequently_atTop]
    intro M
    obtain ⟨n, hn, a, ha, b, hb, hab, hpa, hpb⟩ := h (Nat.nth Nat.Prime M)
    have hb168 : b ≤ 168 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb; omega
    set p := n + a
    set q := n + b
    have hpq : p < q := by omega
    refine ⟨Nat.count Nat.Prime p, ?_, ?_⟩
    · calc M = Nat.count Nat.Prime (Nat.nth Nat.Prime M) :=
            (Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime M).symm
        _ ≤ Nat.count Nat.Prime p := Nat.count_monotone _ (by omega)
    · have hnp : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hpa
      have hnq : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hpb
      have hlt : Nat.count Nat.Prime p < Nat.count Nat.Prime q := Nat.count_strict_mono hpa hpq
      have hle : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) ≤ q := by
        rw [← hnq]; exact Nat.nth_monotone Nat.infinite_setOfPred_prime hlt
      rw [hnp]; omega
  apply Filter.liminf_le_of_frequently_le'
  refine hfreq.mono fun m hm => ?_
  have hr : ((Nat.nth Nat.Prime (m + 1) : ℕ) : ℝ) - (Nat.nth Nat.Prime m : ℕ) ≤ 168 := by
    have : ((Nat.nth Nat.Prime (m + 1) : ℕ) : ℝ) ≤ (Nat.nth Nat.Prime m : ℕ) + 168 := by
      exact_mod_cast hm
    linarith
  have e1 : ((Nat.nth Nat.Prime (m + 1) : ℕ) : EReal) = (((Nat.nth Nat.Prime (m + 1) : ℕ) : ℝ) : EReal) := rfl
  have e2 : ((Nat.nth Nat.Prime m : ℕ) : EReal) = (((Nat.nth Nat.Prime m : ℕ) : ℝ) : EReal) := rfl
  rw [e1, e2, ← EReal.coe_sub]
  have : ((168 : ℝ) : EReal) = 168 := rfl
  rw [← this]
  exact EReal.coe_le_coe_iff.mpr hr

theorem goal_reduction :
    liminf (fun n : ℕ =>
      (Nat.nth Nat.Prime (n + 1) : EReal) -
      (Nat.nth Nat.Prime n : EReal)) atTop ≤ 168 := gap_of_two_hits two_hits

end SongYue168
