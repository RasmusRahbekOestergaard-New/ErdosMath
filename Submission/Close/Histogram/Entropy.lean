import Submission.Close.Histogram.Code
import Submission.Close.Histogram.Log

/-! Two distinct exponents. Profile entropy controls the common
address hash. The number of bit realizations uses entropy plus
the multiplicity within each profile. -/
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

def entropy := -e.law (fun p _ => bits p)
def loss := e.law (fun p q => bits (p/q))
def slots := ∑ i, e.size (kind L t i)

theorem room : Face.Final.header < e.entropy := by
  cases e
  · rw [entropy,source]
    exact Face.Final.source_header
  · rw [entropy,rows]
    exact Face.Final.row_header

theorem col_loss : col.loss = Face.Final.sourceLoss :=
  source _

theorem row_loss : row.loss = 0 := by
  rw [loss,rows]
  norm_num [Face.Final.rowLaw,bits_one]

theorem slots_boxes {c : ℕ} (B : Order T c) :
    e.slots B.plan t =
      (match e with | col => 623174073103 | row => 1204578648206) * c := by
  change ∑ i, e.size (B.plan t i).kind = _
  rw [B.sum_kinds t e.size]
  cases e <;> exact congrArg (· * c) (by decide)

variable {y : Profile I} (h : e.Matches L t y)
variable {n : ℕ} (hs : schedule L n)

include h in
theorem probability_pos : 0 < e.probability L t y :=
  prod_pos fun i _ => e.Prob_pos L t h i

include h in
theorem codes_pos : 0 < (e.codes L t y).card := by
  rw [e.codes_size]
  exact prod_pos fun i _ => Nat.choose_pos (e.in_range L t h i)

include h hs in
theorem log_profile : bits (e.probability L t y) = -((n : ℝ) * e.entropy) := by
  unfold probability Types.mass
  rw [Log.product _ (e.Prob_pos L t h),entropy,mul_neg,neg_neg]
  exact e.expectation L t hs h (fun p _ => bits p)

include h in
theorem base_product :
    ∏ i, e.q (kind L t i) (y i).val =
      ((e.codes L t y).card : ℝ) / 2^(e.slots L t) := by
  simp only [q,prod_div_distrib,prod_pow_eq_pow_sum,slots,codes_size,Nat.cast_prod]

include h hs in
theorem log_codes :
    bits ((e.codes L t y).card : ℝ) =
      bits (e.probability L t y) + ((e.slots L t : ℝ) - (n : ℝ)*e.loss) := by
  have u : ∀ i, 0 < e.ratio (kind L t i) (y i).val :=
    fun i => e.positive _ _ (e.in_range L t h i)
  have hp := e.probability_pos L t h
  have hc : 0 < ((e.codes L t y).card : ℝ) := Nat.cast_pos.mpr (e.codes_pos L t h)
  have k : bits (∏ i, e.ratio (kind L t i) (y i).val) = (n : ℝ)*e.loss := by
    rw [Log.product _ u]
    exact e.expectation L t hs h (fun p q => bits (p/q))
  unfold ratio at k
  rw [prod_div_distrib,e.base_product L t h] at k
  change bits (e.probability L t y / (((e.codes L t y).card : ℝ) / 2^(e.slots L t))) =
    (n : ℝ)*e.loss at k
  rw [Log.div hp (by positivity),Log.div hc (by positivity),Log.two] at k
  linarith only [k]

end Part
end Close.Histogram
