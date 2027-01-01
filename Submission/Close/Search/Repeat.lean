import Submission.Close.Search.Enumerate
import Submission.Close.Tensor.Integer
import Mathlib.Algebra.BigOperators.Fin

/-! Product of copies of an already verified power. The input to the
new formula need not split into a tensor product. Each row is indexed
by the base-r digits of a single integer rank coordinate. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Close.Search
open Word3 Finset

variable {A O B : Type} {k r R d : ℕ} {T : A → O → B → ℚ}

def piece {X : Type} (x : Fin (d*k) → X) (i : Fin d) (j : Fin k) :=
  x (finProdFinEquiv (i,j))

def copies (D : Form A O B k r) (d : ℕ) : Form A O B (d*k) (r^d) where
  left i x := ∏ j, D.left (finFunctionFinEquiv.symm i j) (piece (d := d) (k := k) x j)
  out i x := ∏ j, D.out (finFunctionFinEquiv.symm i j) (piece (d := d) (k := k) x j)
  right i x := ∏ j, D.right (finFunctionFinEquiv.symm i j) (piece (d := d) (k := k) x j)

theorem lifted (a : Fin (d*k) → A) (o : Fin (d*k) → O) (b : Fin (d*k) → B) :
    Table.lift T a o b = ∏ i : Fin d, Table.lift T (piece (d := d) (k := k) a i)
      (piece (d := d) (k := k) o i) (piece (d := d) (k := k) b i) := by
  unfold Table.lift
  rw [← Fintype.prod_prod_type']
  symm
  exact Fintype.prod_equiv finProdFinEquiv _ _ fun _ => rfl

theorem represents {D : Form A O B k r} (h : D.Represents T) (d : ℕ) :
    (copies D d).Represents T := by
  intro a o b
  rw [lifted (d := d) (k := k)]
  simp_rw [h _ _ _]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]
  refine Fintype.sum_equiv finFunctionFinEquiv _ _ ?_
  intro i
  simp only [copies,Equiv.symm_apply_apply]

theorem Exact.multiple (h : Exact T k (R^k)) (d : ℕ) : Exact T (d*k) (R^(d*k)) := by
  obtain ⟨D,rep⟩ := h
  rw [show R^(d*k) = (R^k)^d by rw [← pow_mul,mul_comm d]]
  exact ⟨_,represents rep d⟩

theorem Exact.transfer (h : Exact T k (R^k)) (div : k ∣ d) : Exact T d (R^d) := by
  obtain ⟨u,e⟩ := div
  rw [e,mul_comm k]
  exact h.multiple _

theorem Exact.enlarge (h : Exact T k r) (le : r ≤ R) : Exact T k R := by
  obtain ⟨D,rep⟩ := h
  exact Tensor.widen rep le

theorem Short.enlarge (h : Short T r) (le : r ≤ R) : Short T R := by
  obtain ⟨k,hk,e⟩ := h
  exact ⟨k,hk,Exact.enlarge e (Nat.pow_le_pow_left le k)⟩

variable [Fintype A] [Fintype O] [Fintype B]

noncomputable def finiteCode (A : Type) [Fintype A] : Encodable A :=
  Encodable.ofEquiv _ (Fintype.equivFin A)

/-- Once the alphabets have been numbered, the rational part is the
same literal search as above. This wrapper also accepts abstract finite
quotients without requiring canonical encodings. -/
noncomputable def build (h : Short T R) : Result T R :=
  letI := finiteCode A
  letI := finiteCode O
  letI := finiteCode B
  generate T R h

end Close.Search
