import Submission.Face.Budget
import Submission.Face.Certificates.Histogram
import Submission.Face.Certificates.Binomial

/-! The source law of Tilt.md at the final frequencies of Move.md.
Each pair of complementary counts contributes twice. The central count of
an even number of bits contributes once. The second argument of a score
is the fair binomial mass at that count. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4200
namespace Face.Final
open Face.LogBounds Face.Certs

def sourceLaw (score : ℝ → ℝ → ℝ) : ℝ :=
  m1 * (
    2*(5000000000/10000000000) * score (5000000000/10000000000) (1/2)) +
  m3 * (
    2*(1255454176/10000000000) * score (1255454176/10000000000) (1/8) +
    2*(3744545824/10000000000) * score (3744545824/10000000000) (3/8)) +
  m5 * (
    2*(315724183/10000000000) * score (315724183/10000000000) (1/32) +
    2*(1565242989/10000000000) * score (1565242989/10000000000) (5/32) +
    2*(3119032828/10000000000) * score (3119032828/10000000000) (10/32)) +
  m6 * (
    2*(158363212/10000000000) * score (158363212/10000000000) (1/64) +
    2*(941219170/10000000000) * score (941219170/10000000000) (6/64) +
    2*(2341674382/10000000000) * score (2341674382/10000000000) (15/64) +
    (3117486472/10000000000) * score (3117486472/10000000000) (20/64))

def rowLaw (score : ℝ → ℝ → ℝ) : ℝ :=
  m1 * (
    2*(1/256) * score (1/256) (1/256) +
    2*(8/256) * score (8/256) (8/256) +
    2*(28/256) * score (28/256) (28/256) +
    2*(56/256) * score (56/256) (56/256) +
    (70/256) * score (70/256) (70/256)) +
  m3 * (
    2*(1/64) * score (1/64) (1/64) +
    2*(6/64) * score (6/64) (6/64) +
    2*(15/64) * score (15/64) (15/64) +
    (20/64) * score (20/64) (20/64)) +
  m5 * (
    2*(1/16) * score (1/16) (1/16) +
    2*(4/16) * score (4/16) (4/16) +
    (6/16) * score (6/16) (6/16)) +
  m6 * (
    2*(1/8) * score (1/8) (1/8) +
    2*(3/8) * score (3/8) (3/8))

def sourceLoss : ℝ := sourceLaw (fun p q => bits (p/q))
def sourceEntropy : ℝ := -(sourceLaw (fun p _ => bits p))
def rowEntropy : ℝ := -(rowLaw (fun p _ => bits p))

theorem laws_normalized :
    sourceLaw (fun _ _ => 1) = m1+m3+m5+m6 ∧
    rowLaw (fun _ _ => 1) = m1+m3+m5+m6 ∧
    2*5000000000 = (10000000000:ℕ) ∧
    2*(1255454176+3744545824) = (10000000000:ℕ) ∧
    2*(315724183+1565242989+3119032828) = (10000000000:ℕ) ∧
    2*(158363212+941219170+2341674382)+3117486472 = (10000000000:ℕ) := by
  norm_num [sourceLaw,rowLaw,m1,m3,m5,m6]

theorem saving_valid : saving < sourceLoss := by
  have h1 := near_loss1_0.1
  have h2 := near_loss3_0.1
  have h3 := near_loss3_1.1
  have h4 := near_loss5_0.1
  have h5 := near_loss5_1.1
  have h6 := near_loss5_2.1
  have h7 := near_loss6_0.1
  have h8 := near_loss6_1.1
  have h9 := near_loss6_2.1
  have h10 := near_loss6_3.1
  norm_num [sourceLaw,sourceLoss,saving,m1,m3,m5,m6,eps] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]

theorem physical_valid : sourceLoss < physical - high := by
  have h1 := near_loss1_0.2
  have h2 := near_loss3_0.2
  have h3 := near_loss3_1.2
  have h4 := near_loss5_0.2
  have h5 := near_loss5_1.2
  have h6 := near_loss5_2.2
  have h7 := near_loss6_0.2
  have h8 := near_loss6_1.2
  have h9 := near_loss6_2.2
  have h10 := near_loss6_3.2
  norm_num [sourceLaw,sourceLoss,physical,high,m1,m3,m5,m6,eps] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]

theorem source_header : header < sourceEntropy := by
  have h1 := near_source1_0.2
  have h2 := near_source3_0.2
  have h3 := near_source3_1.2
  have h4 := near_source5_0.2
  have h5 := near_source5_1.2
  have h6 := near_source5_2.2
  have h7 := near_source6_0.2
  have h8 := near_source6_1.2
  have h9 := near_source6_2.2
  have h10 := near_source6_3.2
  norm_num [sourceLaw,sourceEntropy,header,m1,m3,m5,m6,eps] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]

theorem row_header : header < rowEntropy := by
  have h1 := near_row8_0.2
  have h2 := near_row8_1.2
  have h3 := near_row8_2.2
  have h4 := near_row8_3.2
  have h5 := near_row8_4.2
  have h6 := near_row6_0.2
  have h7 := near_row6_1.2
  have h8 := near_row6_2.2
  have h9 := near_row6_3.2
  have h10 := near_row4_0.2
  have h11 := near_row4_1.2
  have h12 := near_row4_2.2
  have h13 := near_row3_0.2
  have h14 := near_row3_1.2
  norm_num [rowLaw,rowEntropy,header,m1,m3,m5,m6,eps] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ⊢
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]

theorem histogram_room :
    0 < saving ∧ saving < sourceLoss ∧ sourceLoss < physical - high ∧
    header < sourceEntropy ∧ header < rowEntropy :=
  ⟨by norm_num [saving],saving_valid,physical_valid,source_header,row_header⟩

end Face.Final
