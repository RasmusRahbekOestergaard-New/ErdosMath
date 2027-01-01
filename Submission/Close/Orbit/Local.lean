import Submission.Close.Orbit.Orientation
import Submission.Word3.OrbitHistogram
import Submission.Word3.OrbitMatrix

/-! Work in the old frame. A bit is missing exactly when its
translated position lies outside the new source. Each replication
unit is 216 times the original site denominator. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace Close.Orbit
open Close.Physical Close.Physical.Nine Finset
open Shape

def family {α : Type} (x y z w : α) : Shape → α
  | one => x | three => y | five => z | six => w

def per (a : Kind) : ℕ := family 430216867464 488926950582 67089105864 16230018690 (kind a)
def units : ℕ := 43866065311416
def counts (k : ℕ) (i : Pattern) := per i.1 * k

theorem planes : Fintype.card Plane = 9 :=
  (Fintype.card_congr slot).trans (Fintype.card_fin _)

theorem patterns : Fintype.card Pattern = 207 := by
  simp only [Pattern,Fintype.card_prod,planes,Kind,Fintype.card_fin] <;> rfl

theorem per_pos (a : Kind) : 0 < per a := by revert a; decide +kernel
theorem count_pos {k : ℕ} (h : 0 < k) (a : Pattern) : 0 < counts k a :=
  Nat.mul_pos (per_pos a.1) h

theorem total (k : ℕ) : ∑ a, counts k a = units * k := by
  simp only [counts,← sum_mul]
  exact congrArg (fun n => n*k) (by decide +kernel)

theorem amount (s : Shape) :
    ∑ a : Pattern, (if kind a.1 = s then per a.1 else 0) = sites s * 216 := by
  revert s
  decide +kernel

def dist (a b : Kind) (r : Plane) := (shift r (rep a) \ rep b).card
def cross (a b : Pattern) (r : Plane) := dist a.1 b.1 (r+a.2-b.2)

theorem card_shift (r : Plane) (s : Finset Plane) : (shift r s).card = s.card :=
  card_image_of_injective _ (add_right_injective r)

theorem mem_shift (r x : Plane) (s : Finset Plane) : x ∈ shift r s ↔ x-r ∈ s := by
  rw [shift,mem_image]
  constructor
  · rintro ⟨y,h,rfl⟩
    simpa using h
  · intro h
    exact ⟨x-r,h,by abel⟩

theorem lost (a b : Pattern) (r : Plane) :
    (shift r (site a).points \ (site b).points).card = cross a b r := by
  rw [points,points,cross,dist]
  conv_rhs => rw [← card_shift b.2]
  congr 1
  ext i
  simp only [mem_sdiff,mem_shift]
  rw [show i-b.2-(r+a.2-b.2) = i-r-a.2 by abel]

theorem zero (a : Pattern) : cross a a 0 = 0 := by
  simp [cross,dist,shift]

theorem six_bits (a b : Kind) (r : Plane) : dist a b r ≤ 6 := by
  apply (card_le_card (sdiff_subset (s := shift r (rep a)) (t := rep b))).trans
  rw [card_shift]
  exact rep_size a

end Close.Orbit
