import Submission.Close.Shape.Dimensions

/-! Keep the actual selector alphabet, including every displacement
level and prefix. The same upper bound is admissible for both input
alphabets and the result alphabet, for each of the four scores. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Shape
open Close.Color Close.Space Close.Construction Fintype
open Close.Tensor.Transform

variable {p a l : ℕ} [Fact p.Prime]

def trialDigits : ℕ := 1376827000000000000
def paidDigits : ℕ := 1623174696277073103
def coreDigits : ℕ := 1684996155000000000

theorem cap_eq (p a l : ℕ) : cap p a l = cost p (a*l) paidDigits := by
  rw [cap,limit,radix,← pow_add,← pow_mul,cost,paidDigits]
  congr 1
  ring

theorem core_eq (p a l : ℕ) : coreLimit p a l = cost p (a*l) coreDigits := by
  rw [coreLimit,cost,coreDigits,mul_assoc]

theorem stamp_bound {z : ℕ} (hz : 1000000000000000000 + (z + 160) ≤ trialDigits) :
    (stampRate p a z)^l ≤ cost p (a*l) trialDigits := by
  rw [stampRate,radix,← pow_add,← add_mul,← packed]
  exact Nat.pow_le_pow_left (raise _ hz) _

theorem scores (layers : Layers p a height) (l : ℕ) :
    fWidth p a l height ≤ cost p (a*l) trialDigits ∧
    tWidth p a l height ≤ cost p (a*l) trialDigits := by
  rw [fWidth_eq,tWidth_eq]
  exact ⟨(width_le (c := 247186875806000000) layers (by decide) 247186875806000000 l).trans
      (stamp_bound (by decide)),
    (width_le (c := 129639958131000000) layers (by decide) 376826833937000000 l).trans
      (stamp_bound (by decide))⟩

theorem slack : 7 * trialDigits < 6 * paidDigits := by decide

end Close.Shape
