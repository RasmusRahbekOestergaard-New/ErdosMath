import Submission.Close
import Submission.BOne.Closed

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
open scoped Classical
namespace Close.Shape
open Close.Space Close.Color Close.Construction Close.Choose
open OAI.LinearAlgebra.SpectralBooks
private theorem diameter_lt :
    BOne.Acute.diameter trialDigits trialDigits < (paidDigits : ℝ) := by
  unfold BOne.Acute.diameter
  have r : (0:ℝ) < 4*(trialDigits:ℝ)^2 - (trialDigits:ℝ)^2 := by norm_num [trialDigits]
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr r)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt r.le]
  norm_num [trialDigits,paidDigits]
variable {p a l : ℕ} [Fact p.Prime]
theorem small {X Y : Type} [Fintype X] [Fintype Y] (T : X → Y → X → ℚ)
    (h : 0 < a*l) (xy : Fintype.card X ≤ Fintype.card Y)
    (w : Fintype.card Y ≤ cost p (a*l) trialDigits) :
    asymptoticRank T < (cap p a l : ℝ) := by
  let n := p^(a*l)
  have hn : 2 ≤ n := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow h.ne' _)
  have hy : Fintype.card Y ≤ n^trialDigits := by
    unfold n
    rw [← pow_mul,mul_comm (a*l)]
    exact w
  have x := xy.trans hy
  have u := BOne.Verified.acute n trialDigits trialDigits hn (by decide) le_rfl (by decide) T x hy x
  apply u.trans_lt
  have eq : cap p a l = n^paidDigits := by
    unfold n
    rw [cap_eq,← pow_mul,mul_comm (a*l)]; rfl
  conv_rhs => rw [eq,Nat.cast_pow,← Real.rpow_natCast]
  exact Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < (n:ℝ) by exact_mod_cast (show 1 < n from hn)) diameter_lt
variable (B : Block p a)
theorem first_small (hl : height ≤ l) (b : Bool) :
    asymptoticRank (first B l b) < (cap p a l : ℝ) := by
  apply small _ (Nat.mul_pos B.positive (height_pos.trans_le hl))
  · exact Search.input_fits
  · exact (scores B.layers l).1
theorem last_small (hl : height ≤ l) (b : Bool) :
    asymptoticRank (last B l b) < (cap p a l : ℝ) := by
  apply small _ (Nat.mul_pos B.positive (height_pos.trans_le hl))
  · exact Search.input_fits
  · exact (scores B.layers l).2
end Close.Shape

namespace Race
open Close OAI.LinearAlgebra.SpectralBooks
def Installation.MainRank {κ : ℕ} (I : Installation κ) : Prop :=
  letI : Fact I.p.Prime := I.prime
  asymptoticRank (Shape.main I.block I.l) < (Space.coreLimit I.p I.a I.l : ℝ)

theorem Installation.ranks_iff_main {κ : ℕ} (I : Installation κ) :
    I.Ranks ↔ I.MainRank := by
  let : Fact I.p.Prime := I.prime
  exact ⟨fun h => h.1, fun h =>
    ⟨h, Shape.first_small I.block I.large, Shape.last_small I.block I.large⟩⟩

theorem bound_of_main (h : ∀ κ, ∃ I : Installation κ, I.MainRank) :
    EndStatement.ThreeSum.SolvedInTime ((1814636116 : Rat) / 1000000000) := by
  apply bound_of_ranks
  intro κ
  obtain ⟨I, hi⟩ := h κ
  exact ⟨I, I.ranks_iff_main.mpr hi⟩
end Race
