import Submission.Close.Histogram.Weight
import Submission.Close.Types.Peak

/-! Integer multiples of the table denominators make the actual
histogram predicate the central fiber of the product distribution. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Histogram
open Close.Physical Close.Physical.Nine Close.Space Finset
open Face.LogBounds Shape
namespace Part

variable {T I : Type} [Fintype I] (e : Part) (L : Nine.Plan T I) (t : T)

def Prob (s : Shape) (k : Fin 10) := e.r s k.val
def kind (i : I) := (L t i).kind
def probability (y : Profile I) := Types.mass (kind L t) e.Prob y

theorem Prob_nn (s : Shape) (k : Fin 10) : 0 ≤ e.Prob s k := by
  unfold Prob r
  positivity

theorem Prob_sum (s : Shape) : ∑ k, e.Prob s k = 1 := by
  unfold Prob r
  rw [← Finset.sum_div,← Nat.cast_sum,e.total,div_self (Nat.cast_pos.mpr (e.denom_pos s)).ne']

theorem Prob_pos {y : Profile I} (h : e.Matches L t y) (i : I) :
    0 < e.Prob (kind L t i) (y i) := by
  have u := (e.support (kind L t i) (y i)).mpr (e.in_range L t h i)
  exact div_pos (Nat.cast_pos.mpr u) (Nat.cast_pos.mpr (e.denom_pos _))

def Integral := ∀ s, e.denominator s ∣ (bins L t s).card

def center (s : Shape) (k : Fin 10) :=
  (bins L t s).card / e.denominator s * e.numerator s k.val

theorem central (hc : e.Integral L t) (s : Shape) (k : Fin 10) :
    e.denominator s * e.center L t s k = (bins L t s).card * e.numerator s k.val := by
  rw [center,← mul_assoc,Nat.mul_div_cancel' (hc s)]

theorem block_eq (s : Shape) : Types.block (kind L t) s = bins L t s := by
  unfold Types.block bins kind; congr 1
theorem hist_eq (y : Profile I) (s : Shape) (k : Fin 10) : Types.hist (kind L t) y s k = howMany L t y s k := by
  unfold Types.hist howMany; rw [block_eq]; congr 1; ext; simp

theorem is_center (hc : e.Integral L t) :
    Types.Center (kind L t) e.Prob (e.center L t) := by
  intro s k
  rw [block_eq]
  change _ = ((bins L t s).card : ℝ) * e.r s k.val
  have u : 0 < (e.denominator s : ℝ) := Nat.cast_pos.mpr (e.denom_pos s)
  rw [r,← mul_div_assoc,eq_div_iff u.ne',mul_comm]
  exact_mod_cast e.central L t hc s k

def profiles := univ.filter (e.Matches L t)

theorem fiber_eq (hc : e.Integral L t) :
    e.profiles L t = Types.fiber (kind L t) (e.center L t) := by
  ext y
  simp only [profiles,Types.fiber,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    funext s k
    rw [hist_eq]
    exact Nat.eq_of_mul_eq_mul_left (e.denom_pos s)
      ((h s k).trans (e.central L t hc s k).symm)
  · intro h s k
    rw [← hist_eq]
    rw [h,e.central L t hc]

def overhead (I : Type) [Fintype I] := (Fintype.card I + 1)^40

theorem overhead_pos : 0 < overhead I := pow_pos (Nat.succ_pos _) _

theorem peak (hc : e.Integral L t) :
    1 ≤ (overhead I : ℝ) * ∑ y ∈ e.profiles L t, e.probability L t y := by
  have a : Fintype.card Shape = 4 := by decide
  have b := Types.peak (kind L t) e.Prob e.Prob_nn e.Prob_sum (e.is_center L t hc)
  rw [Types.possibilities,Fintype.card_fin,a,Types.prob,← e.fiber_eq L t hc] at b
  exact b

theorem integral_boxes {c : ℕ} (B : Order T c) (h : 10^10 ∣ c) :
    e.Integral B.plan t := by
  intro s
  rw [B.number]
  have b : e.denominator s ∣ 10^10 := by cases e <;> cases s <;> decide
  exact dvd_mul_of_dvd_right (b.trans h) _

end Part
end Close.Histogram
