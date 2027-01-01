import Submission.Close.Histogram.Growth
import Submission.Close.Histogram.Sizes

/-! The two word counts and the profile concentration target,
including the loss in the ternary representation of tags. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Histogram
open Close.Physical Close.Physical.Nine Close.Space Finset
open Face.LogBounds Shape
open Close.Output Filter
namespace Rates
variable {p a : ℕ} [Fact p.Prime]

abbrev Sites (p a : ℕ) := Boxes (Space.multiplicity p a)
def span (p a : ℕ) := 10^12 * Space.multiplicity p a
def bitRate (p : ℕ) := (10:ℝ)^18 * (Nat.clog 2 p : ℝ)
def budget (p a : ℕ) := Part.overhead (Sites p a)

theorem span_cast (p a : ℕ) : (span p a : ℝ) = bitRate p * a := by
  unfold span bitRate Space.multiplicity
  push_cast
  ring

theorem boxes_card (c : ℕ) : Fintype.card (Boxes c) = 203083635701*c := by
  unfold Boxes; rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,← sum_mul]
  have u : ∑ s, sites s = 203083635701 := by
    rw [Part.shapes]
    rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]; decide
  rw [u]

theorem card (p a : ℕ) :
    Fintype.card (Sites p a) = (203083635701*1000000*Nat.clog 2 p)*a := by
  unfold Sites; rw [boxes_card,Space.multiplicity]
  ring

theorem positive (p a : ℕ) : 0 < (budget p a : ℝ) := Nat.cast_pos.mpr Part.overhead_pos

theorem small (p : ℕ) {B : ℝ} (hb : 0 < B) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, bits ((budget p a : ℝ)*B) ≤ ε*(a:ℝ) := by
  unfold budget Part.overhead
  simp_rw [card]
  exact Expand.polynomial _ _ hb he

theorem base (p : ℕ) [Fact p.Prime] : 0 < bits p :=
  Log.pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem gain (hp : Wide p) : 10^18*bits p < bitRate p := by
  have high : 2 < p := lt_of_lt_of_le (by decide) (field_le hp)
  exact mul_lt_mul_of_pos_left (Expand.ceil_gap high) (by norm_num)

theorem price (p a z : ℕ) : bits (cost p a z : ℝ) = (z:ℝ)*bits p*a := by
  rw [cost,Nat.cast_pow,Log.power,Nat.cast_mul]
  ring

theorem pay {z : ℕ} {r B : ℝ} (hb : 0 < B) (h : (z:ℝ)*bits p < bitRate p*r) :
    ∀ᶠ a : ℕ in atTop,
      bits ((budget p a : ℝ)*(B*(cost p a z : ℝ))) ≤ (span p a : ℝ)*r := by
  filter_upwards [small p hb (sub_pos.mpr h)] with a ha
  have c : 0 < (cost p a z : ℝ) := Nat.cast_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)
  rw [← mul_assoc,Log.mul (mul_pos (positive p a) hb) c,price,span_cast]
  linarith only [ha]

theorem general (hp : Wide p) {z : ℕ} {r : ℝ} (hz : 0 < z)
    (hr : (z:ℝ) / 10^18 ≤ r) :
    (z:ℝ)*bits p < bitRate p*r := by
  have g := gain hp
  have b : 0 < bitRate p := (mul_pos (by norm_num) (base p)).trans g
  have m := mul_lt_mul_of_pos_right g (show (0:ℝ)<z from Nat.cast_pos.mpr hz)
  exact lt_of_lt_of_le (b := bitRate p*((z:ℝ)/10^18))
    (by linarith only [m]) (mul_le_mul_of_nonneg_left hr b.le)

def required (p a : ℕ) : Part → ℕ
  | .col => cost p a 623173166063000000
  | .row => 3^tags * cost p a 1204578648206000000

def physical : Part → ℝ
  | .col => Face.Final.physical
  | .row => 1.204578648206

theorem required_pos (p a : ℕ) [Fact p.Prime] (e : Part) : 0 < required p a e := by
  have pp := (Fact.out : p.Prime).pos
  cases e <;> unfold required cost <;> positivity

theorem slots {T : Type} (B : Order T (Space.multiplicity p a)) (t : T) (e : Part) :
    (e.slots B.plan t : ℝ) = (span p a : ℝ)*physical e := by
  rw [e.slots_boxes t B]
  cases e <;> norm_num [physical,Face.Final.physical,span] <;> ring

end Rates
end Close.Histogram
