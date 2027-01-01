import Submission.Close.Tensor.Decode
import Submission.Close.Words

noncomputable section
namespace Close.Dense
open Word3 Word3.Ram Word3.Kron

variable {R d s w u v : ℕ} {x y : Vec R d}

/-- The input list is a concatenation in the least-significant-digit-first
order established by Kron.offset. The header length N itself is supplied
by EndStatement.loadWords. -/
def arrays (h : 0 < R) (x y : Vec R d) : List ℤ :=
  List.ofFn (fun j : Fin (2*R^d) =>
    if j.val < R^d then x (digits h d j.val) else y (digits h d (j.val-R^d)))

@[simp] theorem length (h : 0 < R) (x y : Vec R d) :
    (arrays h x y).length = 2*R^d := by simp [arrays]

def input (h : 0 < R) (x y : Vec R d) : Store :=
  Port.tape (R^d) (arrays h x y)

theorem value (h : 0 < R) (x y : Vec R d) {j : ℕ} (hj : j < 2*R^d) :
    input h x y (j+1) =
      if j < R^d then x (digits h d j) else y (digits h d (j-R^d)) := by
  unfold input Port.tape arrays
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hj]
  rfl

theorem init_buffers (hR : 1 < R) (hs : 16+2*R^d ≤ s) (hw : s ≤ w)
    (hr : R ≤ w) (hx : Bounded x u) (hy : Bounded y v) (hu : u ≤ w) (hv : v ≤ w) :
    ∃ m, Run (input (by omega) x y) (1+2*R^d) s w (load R) Port.blank m (loadClock R d) ∧
      Controls m d 16 (16+R^d) (16+2*R^d) ∧ Placed m 16 x ∧ Placed m (16+R^d) y := by
  have h : 0 < R := by omega
  have good (j : ℕ) (hj : j < 2*R^d) : (input h x y (j+1)).natAbs ≤ w := by
    rw [value h x y hj]
    split
    · exact (hx _).trans hu
    · exact (hy _).trans hv
  obtain ⟨m, tr, ctrl, high⟩ := load_run Port.blank hR hs hw hr
    (by omega : 2*R^d < 1+2*R^d) (I := input h x y) rfl good
  refine ⟨m, tr, ctrl, ?_, ?_⟩
  · intro i
    have hi := offset_lt i
    have hj : offset i < 2*R^d := by omega
    rw [high _ hj, value h x y hj, if_pos hi, digits_offset]
  · intro i
    have hi := offset_lt i
    have hj : R^d+offset i < 2*R^d := by omega
    rw [Nat.add_assoc, high _ hj, value h x y hj, if_neg (by omega),
      Nat.add_sub_cancel_left, digits_offset]

/-- The scale is included in the exponent even if the input happens to
be zero and the decoded values are much smaller than the numerators. -/
def exponent (A B C : Mat R) (scale u v : ℕ) :=
  wordExp A B C 1 u v + bits scale + 1

theorem caps (A B C : Mat R) (scale u v d : ℕ) (hR : 1 < R) :
    let N := R^d
    let w := Words.budget N (exponent A B C scale u v)
    16 + 3*N ≤ w ∧ (N+2)^u ≤ w ∧ (N+2)^v ≤ w ∧ scale ≤ w ∧ scale^d ≤ w ∧
      Caps w R d ((N+2)^u) ((N+2)^v) (magnitude A) (magnitude B) (magnitude C) := by
  intro N w
  let k := exponent A B C scale u v
  have hp (j : ℕ) (hj : j ≤ k) : (N+2)^j ≤ w :=
    Nat.pow_le_pow_right (by omega) hj
  have bound : (N+2)^wordExp A B C 1 u v ≤ w := hp _ (by unfold k exponent; omega)
  have q : R^d ≤ (N+2)^1 := by unfold N; rw [pow_one]; omega
  obtain ⟨_, space, all⟩ := batch_caps (A := A) (B := B) (C := C)
    (by omega : 2 ≤ N+2) hR q (le_refl ((N+2)^u)) (le_refl ((N+2)^v)) bound
  have hs := hp (bits scale) (by unfold k exponent; omega)
  have hs' : scale^d ≤ w := by
    apply (Nat.pow_le_pow_left (fixed_le hR scale) d).trans
    rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    exact (Nat.pow_le_pow_left (by unfold N; omega : R^d ≤ N+2) _).trans hs
  exact ⟨space, hp _ (by unfold k exponent wordExp resultExp; omega),
    hp _ (by unfold k exponent wordExp resultExp; omega),
    (fixed_le (by omega : 2 ≤ N+2) scale).trans hs, hs', all⟩

end Close.Dense
