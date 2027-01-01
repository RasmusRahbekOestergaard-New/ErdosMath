import Submission.Close.Tensor.Cost
import Submission.Close.Tensor.Tail

noncomputable section
open scoped Classical
namespace Close.Dense
open Word3 Word3.Kron Word3.IntegerTable Word3.Denom

variable {A C B : Type} [Fintype A] [Fintype B] {R d u v W : ℕ}

def encode {X : Type} [Fintype X] (e : X ↪ Fin R) (x : (Fin d → X) → ℤ) : Vec R d :=
  pad (spread e d) x

def tape (S : Square A C B R) (hR : 1 < R)
    (x : (Fin d → A) → ℤ) (y : (Fin d → B) → ℤ) : List ℤ :=
  (↑(R^d) : ℤ) :: arrays (by omega) (encode S.ia x) (encode S.ib y)

def read (S : Square A C B R) (M : Boost.RAM.Memory W) (i : Fin d → C) : ℤ :=
  (M (address (spread S.ic d i))).toInt

theorem square_exec {T : Tensor.Tensor A C B} {S : Square A C B R}
    (valid : S.Valid T) (hr : 1 < R)
    {x : (Fin d → A) → ℤ} {y : (Fin d → B) → ℤ}
    (hx : ∀ i, (x i).natAbs ≤ (R^d+2)^u) (hy : ∀ i, (y i).natAbs ≤ (R^d+2)^v)
    (words : Words.width (exponent S.left S.right S.out S.scale u v) * ((R^d).log2+1) ≤ W) :
    ∃ M, EndStatement.exec (program S.left S.right S.out S.scale)
        (elapsed S.left S.right S.out S.scale u v d) 0
        (EndStatement.loadWords W (tape S hr x y)) = some (true, M) ∧
      (∀ i q, IntegerTable.sum T x y i = (q : ℤ) → read S M i = q) ∧
      elapsed S.left S.right S.out S.scale u v d ≤
        factor S.left S.right S.out S.scale u v * R^d * ((R^d).log2+1)^3 := by
  have hX : Bounded (encode S.ia x) ((R^d+2)^u) := pad_bounded (spread S.ia d) hx
  have hY : Bounded (encode S.ib y) ((R^d+2)^v) := pad_bounded (spread S.ib d) hy
  obtain ⟨M, done, out⟩ := execute S.left S.right S.out S.pos hr hX hY words
  refine ⟨M, done, ?_, elapsed_bound _ _ _ _ _ _ _ hr⟩
  intro i q hq
  exact (out (spread S.ic d i)).trans (IntegerTable.recovered valid hq)

def evalInt (g : A → C → B → ℤ) (x : (Fin d → A) → ℤ) (y : (Fin d → B) → ℤ)
    (i : Fin d → C) : ℤ := ∑ a, ∑ b, (∏ j, g (a j) (i j) (b j)) * x a * y b

theorem eval_cast (g : A → C → B → ℤ) (x : (Fin d → A) → ℤ)
    (y : (Fin d → B) → ℤ) (i : Fin d → C) :
    IntegerTable.sum (fun a c b => (g a c b : ℚ)) x y i = (evalInt g x y i : ℚ) := by
  simp only [IntegerTable.sum, Table.lift, evalInt, Int.cast_sum, Int.cast_prod, Int.cast_mul]

theorem integer_exec (g : A → C → B → ℤ) {S : Square A C B R}
    (valid : S.Valid (fun a c b => (g a c b : ℚ))) (hr : 1 < R)
    {x : (Fin d → A) → ℤ} {y : (Fin d → B) → ℤ}
    (hx : ∀ i, (x i).natAbs ≤ (R^d+2)^u) (hy : ∀ i, (y i).natAbs ≤ (R^d+2)^v)
    (words : Words.width (exponent S.left S.right S.out S.scale u v) * ((R^d).log2+1) ≤ W) :
    ∃ M, EndStatement.exec (program S.left S.right S.out S.scale)
        (elapsed S.left S.right S.out S.scale u v d) 0
        (EndStatement.loadWords W (tape S hr x y)) = some (true, M) ∧
      ∀ i, read S M i = evalInt g x y i := by
  obtain ⟨M, done, out, _⟩ := square_exec valid hr hx hy words
  exact ⟨M, done, fun i => out i _ (eval_cast _ _ _ _)⟩

end Close.Dense
