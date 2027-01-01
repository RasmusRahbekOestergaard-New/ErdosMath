/- The grouping permutation is the adjacent-block equivalence in
BOne.Regroup (Apache-2.0). Here both sides are integer sums, composed
with actual RAM reads of the powers and their requested coordinates. -/
import Submission.Close.Slices.All

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Slices
open Word3 Word3.Ram BOne.Arrays Word3.IntegerTable

variable {A U : Type} {d k : ℕ}

def group (k d : ℕ) (A : Type) : (Fin (d*k) → A) ≃ (Fin d → Fin k → A) where
  toFun x i j := x (finProdFinEquiv (i,j))
  invFun x i := x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv x := funext fun i => congrArg x ((finProdFinEquiv (m:=d) (n:=k)).apply_symm_apply i)
  right_inv x := by funext i j; simp

def compress (k d : ℕ) (x : (Fin (d*k) → A) → ℤ) := x ∘ (group k d A).symm

def block (T : A → U → A → ℤ) (k : ℕ) (x : Fin k → A) (o : Fin k → U) (y : Fin k → A) :=
  ∏ j, T (x j) (o j) (y j)

theorem block_product (T : A → U → A → ℤ) (x y : Fin (d*k) → A) (o : Fin (d*k) → U) :
    block (block T k) d (group k d A x) (group k d U o) (group k d A y) =
    block T (d*k) x o y := by
  unfold block
  rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv finProdFinEquiv _ _ fun _ => rfl

variable [Fintype A] [Fintype U]

theorem block_eval (T : A → U → A → ℤ) (x y : (Fin (d*k) → A) → ℤ)
    (o : Fin (d*k) → U) :
    Dense.evalInt (block T k) (compress k d x) (compress k d y) (group k d U o) =
    Dense.evalInt T x y o := by
  symm
  unfold Dense.evalInt
  refine Fintype.sum_equiv (group k d A) _ _ fun i => ?_
  refine Fintype.sum_equiv (group k d A) _ _ fun j => ?_
  simp only [compress,Function.comp_apply,Equiv.symm_apply_apply]
  exact congrArg (fun w => w*x i*y j) (block_product (d := d) (k := k) T i j o).symm

variable {X : Type} {C : Context X} {N i j : X → ℕ} {R : ℕ}

def depth (i j : X → ℕ) (k : ℕ) (x : X) := (i x+j x)*k

theorem pack_input {v : (t : X) → (Fin (depth i j k t) → A) → ℤ}
    (h : Access C (depth i j k) v) :
    Access C (fun t => i t + j t) (fun t => compress k _ (v t)) := by
  intro Y D π e u hu
  exact h e _ (Series.flatten (m := fun y => i (π y)+j (π y)) (d := k) hu)

theorem pack_query {v : (t : X) → Fin (N t) → Fin (depth i j k t) → U}
    (h : AtSeries C N (depth i j k) v) :
    AtSeries C N (fun t => i t+j t) (fun t z => group k _ U (v t z)) := by
  intro Y D π e u hu
  exact Series.chunks (m := fun y => i (π y)+j (π y)) (d := k) (h e u hu)

theorem bundled [Nonempty A] (T : A → U → A → ℤ)
    {S : Square (Fin k → A) (Fin k → U) (Fin k → A) R}
    (valid : S.Valid (Table.lift (fun a c b => (T a c b : ℚ)))) (hr : 0 < R)
    {x y : (t : X) → (Fin (depth i j k t) → A) → ℤ}
    {o : (t : X) → Fin (N t) → Fin (depth i j k t) → U}
    (n : NatFast C N) (a : Width C i) (b : Width C j)
    (left : Access C (depth i j k) x) (right : Access C (depth i j k) y)
    (out : AtSeries C N (depth i j k) o)
    (cap : ∀ t, Fintype.card A ^ depth i j k t ≤ R^j t) :
    Paid C (work R j N) (cost R i j N) (M := N)
      (fun t z => Dense.evalInt T (x t) (y t) (o t z)) := by
  have val : S.Valid (fun a c b => (block T k a c b : ℚ)) := by
    intro u v w
    simpa only [block,Int.cast_prod,Table.lift] using valid u v w
  have fit (t : X) : Fintype.card (Fin k → A) ^ (i t+j t) ≤ R^j t := by
    rw [Fintype.card_fun,Fintype.card_fin,← Nat.pow_mul,Nat.mul_comm k]
    exact cap t
  have raw := exactRun (block T k) val hr n a b (pack_input left) (pack_input right)
    (pack_query out) fit
  exact raw.replace fun t z => block_eval (d := i t+j t) (k := k) T (x t) (y t) (o t z)

end Close.Slices
