import Submission.Close.Tensor.Execute
import Submission.Face.Layers

/-! Encoding the supplier table. The output has a receiver-selected tail
color. The two other colors are functions of the actual input positions.
Repeated labels and coincident supplier rows retain their multiplicity. -/
noncomputable section
open scoped Classical
namespace Close.Color
open Face.Rows Face.Rows.Table Close.Tensor Finset

abbrev Key (H E U : Type) := Row H E U × H
abbrev Letter (H E U W : Type) := (H × E × U) × W
abbrev Ax (d : ℕ) (A : Type) := Fin d → A
abbrev Position (d : ℕ) (H E : Type) := Ax d H × Ax d E
abbrev Grid (d : ℕ) (H E U W : Type) [AddCommGroup H] [AddCommGroup E]
    [AddCommGroup U] [AddCommGroup W] := Table (Position d H E) (Ax d U) (Ax d W)

variable {H E U W V I O C P J : Type}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [AddCommGroup P] [AddCommGroup J] [Fintype V]

/-- (row high, row low, summed front color, right high). -/
def join (a b : Letter H E U W) : Key H E U :=
  (((a.1.1+b.1.1, a.1.2.1+b.1.2.1), a.1.2.2+b.1.2.2), b.1.1)

def g (key : V → Key H E U) (pay : C → V → ℤ)
    (a : Letter H E U W) (c : C × W) (b : Letter H E U W) : ℤ :=
  ∑ v, if key v = join a b ∧ a.2+b.2 = c.2 then pay c.1 v else 0

def mark (p : P) (j : J) (k : P × J) (t : E × U) : Key (P × J) E U :=
  ((((p,j)+k,t.1),t.2),k)

def head (z : Key (P × J) E U) : P := (z.1.1.1 - z.2).1

@[simp] theorem head_mark (p : P) (j : J) (k : P × J) (t : E × U) :
    head (mark p j k t) = p := by simp [head, mark]

theorem join_mark (a b : Letter (P × J) E U W) :
    join a b = mark a.1.1.1 a.1.1.2 b.1.1 (a.1.2 + b.1.2) := rfl

/-- The head is derived from the high part of the left input. -/
def gated (key : V → Key (P × J) E U) (header : I → P) (pay : I × O → V → ℤ)
    (c : I × O) (v : V) : ℤ :=
  if header c.1 = head (key v) then pay c v else 0

def block (key : V → Key (P × J) E U) (header : I → P) (pay : I × O → V → ℤ) :
    Block P I O J (P × J) (E × U) where
  header := header
  g i o j k t := ∑ v, if key v = mark (header i) j k t then (pay (i,o) v : ℚ) else 0

theorem gate_entry (q : Key (P × J) E U) (x p : P) (j : J) (k : P × J)
    (t : E × U) (w z : W) (m : ℤ) :
    delta x p * (if q = mark x j k t then (m : ℚ) else 0) * delta w z =
      ((if q = mark p j k t ∧ w = z then (if x = head q then m else 0) else 0 : ℤ) : ℚ) := by
  by_cases e : q = mark p j k t
  · subst q
    by_cases h : x = p <;> by_cases he : w = z <;> simp [delta, h, he]
  · by_cases h : x = p
    · subst x
      simp [e]
    · simp [delta, h, e]

theorem block_entry (key : V → Key (P × J) E U) (header : I → P)
    (pay : I × O → V → ℤ) :
    (block key header pay).full W =
      fun a c b => (g key (gated key header pay) a c b : ℚ) := by
  funext a c b
  simp only [block, Block.full, withTail, Block.raw, g, gated, join_mark, Int.cast_sum,
    Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro v _
  convert gate_entry (key v) (header c.1.1) a.1.1.1 a.1.1.2 b.1.1 (a.1.2+b.1.2) (a.2+b.2) c.2 (pay c.1 v) using 1 <;> congr 2 <;> exact Subsingleton.elim _ _

omit [AddCommGroup E] [AddCommGroup U] [Fintype V] in
/-- After fixing a header there is no test left to run for that header. -/
theorem supported (key : V → Key (P × J) E U) (header : I → P)
    (pay : I × O → V → ℤ) (ok : ∀ c v, pay c v ≠ 0 → header c.1 = head (key v)) :
    gated key header pay = pay := by
  funext c v
  by_cases h : pay c v = 0
  · simp [gated, h]
  · simp [gated, ok c v h]

/-- Multiplication of coordinates, with all rejected choices assigned
zero. In particular there is no distinctness assumption on key. -/
theorem filter_product {d : ℕ} (p : Fin d → Prop) [DecidablePred p] (w : Fin d → ℤ) :
    (∏ i, if p i then w i else 0) = if ∀ i, p i then ∏ i, w i else 0 := by
  by_cases h : ∀ i, p i
  · rw [if_pos h]
    exact prod_congr rfl fun i _ => if_pos (h i)
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [if_neg h]
    exact prod_eq_zero (mem_univ i) (if_neg hi)

end Close.Color
