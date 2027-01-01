import Submission.Face.Glide

/-! Final decimal constants denote exact elements of the reals.
All scalar certificates here are closed comparisons over rational expressions.
The logarithmic moment bounds are separate from these comparisons. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4500
namespace Face.Padded

def physical : ℝ := 0.623174073103
def high : ℝ := 0.623173166063
def low : ℝ := 0.376826833937
def front : ℝ := 0.247186875806
def tailRate : ℝ := 0.129639958131
def tag : ℝ := 0.042608227600
def active : ℝ := 0.191401429337
def removed : ℝ := 0.185363887
def saving : ℝ := 0.000000907000
def header : ℝ := 0.362954062
def freq : ℝ := 0.624013709743
def width : ℝ := 1.247186875806
def raw : ℝ := 1.870360948909
def outWidth : ℝ := 1.678898001972
def rankRate : ℝ := 1.684996155
def innerTime : ℝ := 1.8146361135
def timeRate : ℝ := 1.814636116
def spaceRate : ℝ := 1.623175

def a : ℝ := header/2
def b : ℝ := freq/2
def nu : ℝ := 0.5872434
def xi : ℝ := 1.0952361
def residual : ℝ := b - nu*a

/-- The two projections have been rounded inward. The validity test is the
Gram determinant, independent of how these particular numbers were found. -/
def path : Glide where
  u := width-a-b
  v := width-b
  w := outWidth-a
  p := 0.8703933117307
  q := 1.4953179957411
  s := xi*a

def vUp : ℝ := 0.75370298993451
def wUp : ℝ := 1.29898259604952
def edgeA : ℝ := path.u + residual
def edgeB : ℝ := vUp + residual
def edgeC : ℝ := wUp

def area16 (i j k : ℝ) : ℝ := ((i+j)^2-k^2)*(k^2-(i-j)^2)
def fourProd (i j k : ℝ) : ℝ := 4*i^2*j^2*k^2
def matrixFormula (l m : ℝ) : ℝ :=
  1 + m + ((1+m)*l-m)^2/(4*m*l)

theorem path_valid : path.Valid := by
  constructor <;>
    norm_num [path, Glide.cross, width, outWidth, a, b, header, freq, xi]

theorem left_endpoint : Glide.leg path.v path.p path.s ≤ vUp := by
  unfold Glide.leg
  apply (Real.sqrt_le_left (by norm_num [vUp] : 0 ≤ vUp)).mpr
  norm_num [path, width, a, b, header, freq, xi, vUp]

theorem right_endpoint : Glide.leg path.w path.q path.s ≤ wUp := by
  unfold Glide.leg
  apply (Real.sqrt_le_left (by norm_num [wUp] : 0 ≤ wUp)).mpr
  norm_num [path, outWidth, a, header, xi, wUp]

theorem residual_pos : 0 < residual := by
  norm_num [residual, nu, b, a, freq, header]

theorem edge_values :
    edgeA = 0.9591386560996546 ∧ edgeB = 0.9591386560996646 ∧
    edgeC = 1.29898259604952 := by
  norm_num [edgeA, edgeB, edgeC, path, residual, vUp, wUp, nu, a, b, width, header, freq]

theorem matrix_order : 0 < nu ∧ nu ≤ 1 ∧ 1 ≤ xi ∧ xi < (1+xi)*nu := by
  norm_num [nu,xi]

def matrixCeil : ℝ := 0.381526201437

theorem matrix_cost : a * matrixFormula nu xi < matrixCeil := by
  norm_num [matrixCeil, a, header, matrixFormula, nu, xi]


theorem sorted : 0 < edgeA ∧ edgeA ≤ edgeB ∧ edgeB ≤ edgeC ∧ edgeC^2 < 2*edgeB^2 := by
  obtain ⟨i,j,k⟩ := edge_values
  rw [i,j,k]
  norm_num

theorem cap : 2*edgeB^2 / Real.sqrt (4*edgeB^2-edgeC^2) < rankRate - matrixCeil := by
  rw [edge_values.2.1,edge_values.2.2]
  unfold rankRate matrixCeil
  apply (div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem bills :
    outWidth = raw - (low-removed) ∧
    rankRate + tailRate < innerTime ∧
    raw-removed-saving+low-front < innerTime ∧
    raw+(low-removed)-saving+low-2*front-tailRate < innerTime ∧
    innerTime+13/10^10 < timeRate ∧ timeRate < 1.8155782692290876256 := by
  norm_num [outWidth,raw,low,removed,rankRate,tailRate,innerTime,saving,front,timeRate]

end Face.Padded
