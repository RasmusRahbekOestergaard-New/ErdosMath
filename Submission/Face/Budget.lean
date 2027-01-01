import Submission.Face.LogBounds

/-! Constants retained from Face.Parameters and Face.Budget for the
physical estimates. No dependencies on spectral certificates. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4500
namespace Face.Final

def physical : ℝ := 0.623174073103
def high : ℝ := 0.623173166063
def low : ℝ := 0.376826833937
def front : ℝ := 0.247186875806
def tailRate : ℝ := 0.129639958131
def tag : ℝ := 0.042608227600
def active : ℝ := 0.192226833937
def removed : ℝ := 0.184600000000
def saving : ℝ := 0.000000907000
def header : ℝ := 0.362954062
def freq : ℝ := 0.624013709743
def width : ℝ := 1.247186875806
def raw : ℝ := 1.870360948909
def outWidth : ℝ := 1.678134114972
def m1 : ℝ := 0.017925702811
def m3 : ℝ := 0.162975650194
def m5 : ℝ := 0.016772276466
def m6 : ℝ := 0.005410006230
def mass (x₁ x₃ x₅ x₆ : ℝ) : ℝ := m1*x₁ + m3*x₃ + m5*x₅ + m6*x₆

def missingCap : ℝ := 0.711183854865

end Face.Final
