import Submission.Face.Budget
import Submission.Face.Certificates.Moments

/-! The four moment rows from the nine-site plane. The two four-by-four
rational tables are the averages over the second orbit. Equality to
averages of the actual affine masks is a separate combinatorial obligation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Face.Final
open Face.LogBounds Face.Certs

def totalMass : ℝ := m1 + m3 + m5 + m6
def x1 : ℝ := 0.146866070956
def x3 : ℝ := 0.790634015519
def x5 : ℝ := 0.049811189433
def x6 : ℝ := 0.012688724092

theorem positive_weights :
    0 < m1 ∧ 0 < m3 ∧ 0 < m5 ∧ 0 < m6 ∧
    0 < x1 ∧ 0 < x3 ∧ 0 < x5 ∧ 0 < x6 ∧ x1+x3+x5+x6=1 := by
  norm_num [m1,m3,m5,m6,x1,x3,x5,x6]

def negativeFactor (m x a b c d : ℝ) : ℝ :=
  (m/totalMass)/x * (a*x1 + b*x3 + c*x5 + d*x6)
def positiveFactor (a b c d : ℝ) : ℝ := mass a b c d / totalMass

/-- Counts of shifts with 0, 1, 2, 3 missing bits. -/
def sameFactor (t a b c d : ℝ) : ℝ := (a + b*t + c*t^2 + d*t^3)/9

def sameNeg : ℝ := mass
  (bits (sameFactor (1/2) 1 8 0 0))
  (bits (sameFactor (1/2) 1 0 6 2))
  (bits (sameFactor (1/2) 1 0 4 4))
  (bits (sameFactor (1/2) 1 0 6 2))

def diffNeg : ℝ := mass
  (bits (negativeFactor m1 x1 (5/9) (2/3) (7/9) (5/6)))
  (bits (negativeFactor m3 x3 (1/6) (163/576) (65/144) (323/576)))
  (bits (negativeFactor m5 x5 (7/144) (65/576) (217/864) (13/36)))
  (bits (negativeFactor m6 x6 (5/192) (323/4608) (13/72) (163/576)))

def samePos : ℝ := mass
  (bits (sameFactor 2 1 8 0 0))
  (bits (sameFactor 2 1 0 6 2))
  (bits (sameFactor 2 1 0 4 4))
  (bits (sameFactor 2 1 0 6 2))

def diffPos : ℝ := mass
  (bits (positiveFactor (17/9) (20/3) (208/9) (128/3)))
  (bits (positiveFactor (5/3) (323/72) (104/9) (163/9)))
  (bits (positiveFactor (13/9) (26/9) (289/54) (65/9)))
  (bits (positiveFactor (4/3) (163/72) (65/18) (323/72)))

def missingRate : ℝ := active + max (tag-low) (max samePos (tag+diffPos))

theorem sameNeg_bound : low - tag + sameNeg < 0 := by
  have h1 := near_sameNeg1.2
  have h2 := near_sameNeg3.2
  have h3 := near_sameNeg5.2
  have h4 := near_sameNeg6.2
  norm_num [sameNeg,
    mass,tag,low,active,missingCap,sameFactor,positiveFactor,negativeFactor,totalMass,
    x1,x3,x5,x6,m1,m3,m5,m6,eps] at h1 h2 h3 h4 ⊢
  linarith only [h1,h2,h3,h4]

theorem diffNeg_bound : low + diffNeg < 0 := by
  have h1 := near_diffNeg1.2
  have h2 := near_diffNeg3.2
  have h3 := near_diffNeg5.2
  have h4 := near_diffNeg6.2
  norm_num [diffNeg,
    mass,tag,low,active,missingCap,sameFactor,positiveFactor,negativeFactor,totalMass,
    x1,x3,x5,x6,m1,m3,m5,m6,eps] at h1 h2 h3 h4 ⊢
  linarith only [h1,h2,h3,h4]

theorem samePos_bound : active + samePos < missingCap := by
  have h1 := near_samePos1.2
  have h2 := near_samePos3.2
  have h3 := near_samePos5.2
  have h4 := near_samePos6.2
  norm_num [samePos,
    mass,tag,low,active,missingCap,sameFactor,positiveFactor,negativeFactor,totalMass,
    x1,x3,x5,x6,m1,m3,m5,m6,eps] at h1 h2 h3 h4 ⊢
  linarith only [h1,h2,h3,h4]

theorem diffPos_bound : active + (tag + diffPos) < missingCap := by
  have h1 := near_diffPos1.2
  have h2 := near_diffPos3.2
  have h3 := near_diffPos5.2
  have h4 := near_diffPos6.2
  norm_num [diffPos,
    mass,tag,low,active,missingCap,sameFactor,positiveFactor,negativeFactor,totalMass,
    x1,x3,x5,x6,m1,m3,m5,m6,eps] at h1 h2 h3 h4 ⊢
  linarith only [h1,h2,h3,h4]

theorem missing_bound : missingRate < missingCap := by
  unfold missingRate
  have h₀ : tag-low < missingCap - active := by norm_num [tag,low,missingCap,active]
  have h₁ : samePos < missingCap - active := by linarith only [samePos_bound]
  have h₂ : tag+diffPos < missingCap - active := by linarith only [diffPos_bound]
  have h := max_lt h₀ (max_lt h₁ h₂)
  linarith only [h]

theorem moments :
    low - tag + sameNeg < 0 ∧ low + diffNeg < 0 ∧ missingRate < missingCap :=
  ⟨sameNeg_bound,diffNeg_bound,missing_bound⟩

end Face.Final
