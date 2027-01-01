import Submission.Close.Tensor.Scatter

noncomputable section
open scoped Classical
namespace Close.Color
open Face.Rows Face.Rows.Table Finset

variable {d : ℕ} {H E U W V C : Type}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype V] [Fintype H] [Fintype E] [Fintype U] [Fintype W]

variable (L : Grid d H E U W)

theorem one_supplier (z : Position d H E) (q : Row (Ax d H) (Ax d E) (Ax d U))
    (h : Ax d H) (w : ℤ) :
    (∑ x, ∑ y : Position d H E,
      (if y.1 = h ∧ x = q.1 - y ∧ L.pass z x y q.2 then w else 0) * L.a x * L.b y) =
      w * ∑ j, L.entry z q h j := by
  have row (y : Position d H E) :
      (∑ x, (if y.1 = h ∧ x = q.1 - y ∧ L.pass z x y q.2 then w else 0) *
        L.a x * L.b y) =
      if y.1 = h then w * L.entry z q y.1 y.2 else 0 := by
    by_cases eq : y.1 = h
    · rw [if_pos eq, sum_eq_single (q.1-y)]
      · have ey : L.entry z q y.1 y.2 =
            (if L.pass z (q.1-y) y q.2 then L.a (q.1-y) * L.b y else 0) := rfl
        rw [ey]
        by_cases p : L.pass z (q.1-y) y q.2 <;> simp [eq, p, mul_assoc]
      · intro x _ ne
        simp [ne]
      · simp
    · simp [eq]
  rw [sum_comm]
  simp_rw [row]
  rw [Fintype.sum_prod_type, sum_comm, mul_sum]
  simp

def total (key : V → Key H E U) (weights : Ax d V → ℤ) (z : Position d H E) : ℤ :=
  ∑ v, weights v * ∑ j, L.entry z (rows key v) (cols key v) j

/-- Reindex by whole supplier strings first. An arbitrary shift S and an
arbitrary choice of signed weights give exactly the requested tail entry. -/
theorem rebuild (key : V → Key H E U) (pay : C → V → ℤ)
    (o : Ax d C) (z : Position d H E) :
    Dense.evalInt (g key pay) (leftData L) (rightData L) (request L o z) =
      total L key (mass pay o) z := by
  unfold Dense.evalInt leftData rightData
  rw [scatter_sum (emitA L) (emitB L) L.a L.b
    (fun a b => ∏ i, g key pay (a i) (request L o z i) (b i))]
  simp_rw [coefficients]
  simp only [sum_mul]
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => one_supplier L z (rows key v) (cols key v) (mass pay o v)

theorem requested_mixed (key : V → Key H E U) (pay : C → V → ℤ)
    (o : Ax d C) (v : Ax d V) :
    Dense.evalInt (g key pay) (leftData L) (rightData L)
      (request L o (rows key v).1) =
      L.mixed (rows key) (cols key) (mass pay o) v :=
  rebuild L key pay o (rows key v).1

theorem total_linear {D : Type} [Fintype D] (key : V → Key H E U)
    (h : D → ℤ) (w : D → Ax d V → ℤ) (z : Position d H E) :
    ∑ i, h i * total L key (w i) z =
      total L key (fun v => ∑ i, h i * w i v) z := by
  let k := fun v : Ax d V => ∑ j, L.entry z (rows key v) (cols key v) j
  change (∑ i, h i * ∑ v, w i v * k v) = ∑ v, (∑ i, h i * w i v) * k v
  simp only [mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

/-- The layer labels can be enumerated sequentially. This identity permits
the accumulated table to contain only the requested output positions. -/
theorem corrected {D : Type} [Fintype D] (key : V → Key H E U) (pay : C → V → ℤ)
    (o : D → Ax d C) (h : D → ℤ) (v : Ax d V)
    (one : ∑ i, h i * mass pay (o i) v = 1)
    (recv : (rows key v).2 = L.targetU (rows key v).1)
    (l view : Ax d V → Row (Ax d H) (Ax d E) (Ax d U))
    (split : ∀ u, l u + view u = rows key u) :
    let K := fun u => ∑ i, h i * mass pay (o i) u
    (∑ i, h i * Dense.evalInt (g key pay) (leftData L) (rightData L)
      (request L (o i) (rows key v).1)) -
       (∑ q ∈ hits v (L.matchKey (rows key) (cols key) K l view v),
          L.charge (rows key) (cols key) K q) =
      L.answer (rows key v).1 (cols key v) := by
  intro K
  simp_rw [rebuild]
  rw [total_linear L key h (fun i => mass pay (o i))]
  exact L.correct (rows key) (cols key) K l view v one recv split

end Close.Color
