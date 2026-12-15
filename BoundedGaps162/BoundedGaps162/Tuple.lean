import Mathlib

/-!
# An admissible 36-tuple of diameter 162

`tuple162` is the admissible 35-tuple of diameter 158 used in Glazer's manuscript, with 162 added.
We prove that it has 36 elements, lies in `[0, 162]`, and is admissible: for every prime `p` it
misses a residue class modulo `p`.
-/

namespace BoundedGaps162

/-- A finite set of shifts is admissible if for every prime `p` it misses a residue class mod `p`. -/
def Admissible (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ a < p, ∀ h ∈ H, h % p ≠ a

/-- The 36-tuple of diameter 162. -/
def tuple162 : Finset ℕ :=
  {0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 68, 72, 78, 86, 90, 96, 98, 102,
    110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158, 162}

theorem tuple162_card : tuple162.card = 36 := by decide

theorem tuple162_le : ∀ h ∈ tuple162, h ≤ 162 := by decide

theorem zero_mem_tuple162 : 0 ∈ tuple162 := by decide

theorem mem_tuple162_162 : 162 ∈ tuple162 := by decide

/-- A set with fewer than `p` elements misses a residue class modulo `p`. -/
theorem exists_missed_class_of_card_lt (H : Finset ℕ) (p : ℕ) (hp : H.card < p) :
    ∃ a < p, ∀ h ∈ H, h % p ≠ a := by
  have hlt : (H.image (· % p)).card < (Finset.range p).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt Finset.card_image_le hp
  obtain ⟨a, ha, hna⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, Finset.mem_range.mp ha, fun h hh hEq => hna ?_⟩
  exact Finset.mem_image.mpr ⟨h, hh, hEq⟩

theorem tuple162_admissible : Admissible tuple162 := by
  intro p hp
  by_cases hlarge : 36 < p
  · exact exists_missed_class_of_card_lt _ _ (by rw [tuple162_card]; exact hlarge)
  · have hp36 : p ≤ 36 := not_lt.mp hlarge
    have h2 := hp.two_le
    interval_cases p <;> first | (exfalso; revert hp; decide) | decide

end BoundedGaps162
