import Submission.Close.Layer.Uniform

noncomputable section
open scoped Classical
namespace Close.Color.Layout
open Close.Balance Face.Kernel

variable {P A E U W V G O : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [AddCommGroup G] [Fintype G] [Fintype V] [Fintype P] [Fintype A]
    [Fintype E] [Fintype U] [Fintype W]
    {d l J b : ℕ} (S : Layout P A E U V G O) (hj : 0 < J) (pos : 0 < b) (g : ℕ)

def directRoute (f : Cells d l → Fin J) (v : MatrixWord d l V) :
    Ax d ((S.groups l J (g+l+J)).Output b) :=
  fun i => (S.groups l J (g+l+J)).code pos (schedule hj g f i) (shuffle (perm f) V v i)

theorem direct_mass (f : Cells d l → Fin J) (nz : B (g*d) f ≠ 0)
    (v y : MatrixWord d l V) :
    mass ((S.groups l J (g+l+J)).pay pos) (S.directRoute hj pos g f v)
        (shuffle (perm f) V y) =
      if S.related v y ∧ inside (S.levels J v y) f then 1 else 0 := by
  unfold mass directRoute
  simp_rw [S.one_group, schedule_active hj g f nz]
  rw [filter_product]
  have e := all_cells (perm f)
    (fun t => S.same (v t.1 t.2) (y t.1 t.2))
    (fun t => S.levels J v y t ≤ (f t).val)
  change (if ∀ i j, S.same (v (perm f (i,j)).1 (perm f (i,j)).2)
        (y (perm f (i,j)).1 (perm f (i,j)).2) ∧
        S.levels J v y (perm f (i,j)) ≤ (f (perm f (i,j))).val
      then ∏ _ : Fin d, (1:ℤ) else 0) = _
  simp only [e, Finset.prod_const_one, related, inside]
  congr 1 <;> exact Subsingleton.elim _ _

variable (L : PackedGrid d l P A E U W)

def fetch (f : Cells d l → Fin J) (v : MatrixWord d l V) :
    Ax d (S.Result l J (g+l+J) b W) :=
  request (rotated (perm f) L) (S.directRoute hj pos g f v)
    (posPerm (perm f) P A E (rows (bundleKey S.key) v).1)

def term (f : Cells d l → Fin J) (v : MatrixWord d l V) : ℤ :=
  Dense.evalInt (S.coefficientTable l J (g+l+J) pos W)
      (leftData (rotated (perm f) L)) (rightData (rotated (perm f) L))
      (S.fetch hj pos g L f v)

theorem layer_eq (f : Cells d l → Fin J) (v : MatrixWord d l V) :
    B (g*d) f * S.term hj pos g L f v = B (g*d) f * S.result L pos (g*d) v f := by
  by_cases nz : B (g*d) f ≠ 0
  · rw [S.value,term,coefficientTable,fetch,rebuild,rotated_sum]
    have h :
        (fun y => mass ((S.groups l J (g+l+J)).pay pos) (S.directRoute hj pos g f v)
          (shuffle (perm f) V y)) = S.weight pos (g*d) v f := by
      funext y
      rw [S.direct_mass hj pos g f nz,weight,dif_pos nz,S.routed]
    rw [h]
  · rw [not_not.mp nz,zero_mul,zero_mul]

def combined (J g : ℕ) (L : PackedGrid d l P A E U W) (v : MatrixWord d l V) :=
  L.mixed (rows (bundleKey S.key)) (cols (bundleKey S.key)) (S.coefficient J (g*d) v) v

theorem combine (v : MatrixWord d l V) :
    (∑ f : Cells d l → Fin J, B (g*d) f * S.term hj pos g L f v) =
      S.combined J g L v := by
  simp_rw [S.layer_eq]
  exact S.mixed L pos hj _ _

theorem subtract (ht : 0 < g*d) (a : MatrixWord d l V → Label d l P A E U)
    (v : MatrixWord d l V)
    (recv : (rows (bundleKey S.key) v).2 = L.targetU (rows (bundleKey S.key) v).1) :
    S.combined J g L v - S.correction L J (g*d) a v =
      L.answer (rows (bundleKey S.key) v).1 (cols (bundleKey S.key) v) := by
  unfold combined
  exact L.correct_kernel (rows (bundleKey S.key)) (cols (bundleKey S.key)) a (S.view a)
    v J (g*d) ht (S.related v) (S.self v) (S.levels J v) (S.levels_zero J v) recv
    (fun u => by unfold view; abel)

end Close.Color.Layout
