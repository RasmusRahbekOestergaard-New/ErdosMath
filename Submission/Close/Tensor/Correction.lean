import Submission.Close.Tensor.Routing

/-! From a fixed, compressed coefficient table to the signed-correction
formula of Face.Rows. The same table is used for all nonzero layers. -/
noncomputable section
open scoped Classical
namespace Close.Color.Layout
open Balance Face Face.Rows Face.Rows.Table Face.Kernel

variable {P A E U W V G O : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [AddCommGroup G] [Fintype G] [Fintype V]
    {d l J T b : ℕ} (S : Layout P A E U V G O)

abbrev Source (l : ℕ) (P A E U W : Type) := Letter (High l P A) (Ax l E) (Ax l U) (Ax l W)
abbrev Result (l J c b : ℕ) (W : Type) := (S.groups l J c).Output b × Ax l W

def coefficientTable (l J c : ℕ) (pos : 0 < b) (W : Type) [AddCommGroup W] :
    Source l P A E U W → S.Result l J c b W → Source l P A E U W → ℤ :=
  g (bundleKey S.key) ((S.groups l J c).pay pos)

def readAt (L : PackedGrid d l P A E U W) (pos : 0 < b) (v : MatrixWord d l V)
    (f : Cells d l → Fin J) (nz : B T f ≠ 0) : Ax d (S.Result l J (cap T d l J) b W) :=
  request (rotated (perm f) L) (S.route pos f nz v)
    (posPerm (perm f) P A E (rows (bundleKey S.key) v).1)

variable [Fintype P] [Fintype A] [Fintype E] [Fintype U] [Fintype W]
    (L : PackedGrid d l P A E U W) (pos : 0 < b)

def result (T : ℕ) (v : MatrixWord d l V) (f : Cells d l → Fin J) : ℤ :=
  if nz : B T f ≠ 0 then
    Dense.evalInt (S.coefficientTable l J (cap T d l J) pos W)
      (leftData (rotated (perm f) L)) (rightData (rotated (perm f) L)) (S.readAt L pos v f nz)
  else 0

theorem value (T : ℕ) (v : MatrixWord d l V) (f : Cells d l → Fin J) :
    S.result L pos T v f =
      total L (bundleKey S.key) (S.weight pos T v f) (rows (bundleKey S.key) v).1 := by
  unfold result weight
  by_cases nz : B T f ≠ 0
  · simp only [dif_pos nz, coefficientTable, readAt]
    rw [rebuild, rotated_sum]
  · simp [nz, total]

theorem mixed (hJ : 0 < J) (T : ℕ) (v : MatrixWord d l V) :
    (∑ f : Cells d l → Fin J, B T f * S.result L pos T v f) =
      L.mixed (rows (bundleKey S.key)) (cols (bundleKey S.key)) (S.coefficient J T v) v := by
  simp_rw [S.value]
  rw [total_linear L (bundleKey S.key) (B T) (S.weight pos T v)]
  have e : (fun y => ∑ f : Cells d l → Fin J, B T f * S.weight pos T v f y) =
      S.coefficient J T v := funext (S.expand pos hJ T v)
  rw [e]
  rfl

abbrev Label (d l : ℕ) (P A E U : Type) :=
  Row (Ax d (High l P A)) (MatrixWord d l E) (MatrixWord d l U)

def view (a : MatrixWord d l V → Label d l P A E U) (u : MatrixWord d l V) :=
  rows (bundleKey S.key) u - a u

def correction (J T : ℕ) (a : MatrixWord d l V → Label d l P A E U)
    (v : MatrixWord d l V) : ℤ :=
  let r := rows (bundleKey S.key)
  let y := cols (bundleKey S.key)
  let k := S.coefficient J T v
  ∑ q ∈ hits v (L.matchKey r y k a (S.view a) v), L.charge r y k q

/-- The actual signed polynomial determines every subtraction, including
distinct points with the same decoded position. -/
theorem reconstruct (hJ : 0 < J) (ht : 0 < T)
    (a : MatrixWord d l V → Label d l P A E U) (v : MatrixWord d l V)
    (recv : (rows (bundleKey S.key) v).2 = L.targetU (rows (bundleKey S.key) v).1) :
    (∑ f : Cells d l → Fin J, B T f * S.result L pos T v f) -
      S.correction L J T a v =
    L.answer (rows (bundleKey S.key) v).1 (cols (bundleKey S.key) v) := by
  rw [S.mixed L pos hJ T v]
  exact L.correct_kernel (rows (bundleKey S.key)) (cols (bundleKey S.key)) a (S.view a)
    v J T ht (S.related v) (S.self v) (S.levels J v) (S.levels_zero J v) recv
    (fun u => by unfold view; abel)

end Close.Color.Layout
