import Submission.Close.Tensor.Input
import Submission.Close.Tensor.Integer

/-! An entire tensor power on the original RAM, including the input line,
the two forward sweeps, pointwise product, reverse sweep and decoder. -/
noncomputable section
namespace Close.Dense
open Word3 Word3.Ram Word3.Kron

variable {R d u v W : ℕ} {x y : Vec R d} {A B C : Mat R} {scale : ℕ}

def kernel (A B C : Mat R) (scale : ℕ) : Code :=
  .seq (load R) (.seq (batch A B C) (decode scale))

def clock (R d : ℕ) : ℕ :=
  batchClock R d + 95*d + 236*R^d + 313

def decoded (A B C : Mat R) (scale : ℕ) (x y : Vec R d) : Vec R d :=
  fun i => contract A B C x y i / (scale:ℤ)^d

theorem source (A B C : Mat R) (hp : 0 < scale) (hR : 1 < R)
    (hx : Bounded x ((R^d+2)^u)) (hy : Bounded y ((R^d+2)^v)) :
    ∃ z, Run (input (by omega) x y) (1+2*R^d) (compact (R^d))
        (Words.budget (R^d) (exponent A B C scale u v))
        (kernel A B C scale) Port.blank z (clock R d) ∧
      Placed z 16 (decoded A B C scale x y) := by
  obtain ⟨space, hu, hv, hs, hpow, cap⟩ := caps A B C scale u v d hR
  let w := Words.budget (R^d) (exponent A B C scale u v)
  let I := input (by omega : 0 < R) x y
  let r := 1+2*R^d
  have sw : compact (R^d) ≤ w := space
  have cells : 16+2*R^d ≤ compact (R^d) := by unfold compact; omega
  obtain ⟨m, loadRun, hctl, hX, hY⟩ := init_buffers hR cells sw cap.radix hx hy hu hv
  obtain ⟨n, batchRun, out, _, _, ctrl, _⟩ := batch_exact (I := I) (r := r) hR sw
    (compact_layout (R^d)) (magnitude_bound A) (magnitude_bound B) (magnitude_bound C)
    cap hctl hX hY hx hy
  have fit : Fits w Port.blank := fun _ => Nat.zero_le _
  have safe := batchRun.safe (loadRun.safe fit)
  have hd : d ≤ w := (fit_depth hR d).trans (by omega)
  obtain ⟨z, last, recovered⟩ := decode_run I r
    (by omega : 16+R^d ≤ compact (R^d)) sw hd hp hs hpow ctrl safe
  have et : clock R d = loadClock R d + (batchClock R d + decodeClock (R^d) d + 1) + 1 := by
    unfold clock loadClock decodeClock
    omega
  rw [et]
  refine ⟨z, .seq loadRun (.seq batchRun last), ?_⟩
  intro i
  rw [recovered _ (offset_lt i), out i]
  rfl

def program (A B C : Mat R) (scale : ℕ) : List EndStatement.Instr :=
  Port.native 2 0 (kernel A B C scale) none

def elapsed (A B C : Mat R) (scale u v d : ℕ) :=
  Port.time 2 0 (kernel A B C scale) none
    (Words.digitLimit (R^d) (exponent A B C scale u v)) (clock R d)

def address (i : Index R d) : ℕ := 1 + 2*R^d + (16 + offset i)

/-- At most 16+3N nonnegative work cells, besides the 1+2N input cells.
The width coefficient is independent of d, x and y. -/
theorem execute (A B C : Mat R) (hp : 0 < scale) (hR : 1 < R)
    (hx : Bounded x ((R^d+2)^u)) (hy : Bounded y ((R^d+2)^v))
    (words : Words.width (exponent A B C scale u v) * ((R^d).log2 + 1) ≤ W) :
    ∃ M, EndStatement.exec (program A B C scale) (elapsed A B C scale u v d) 0
        (EndStatement.loadWords W ((↑(R^d) : ℤ) :: arrays (by omega) x y)) = some (true, M) ∧
      ∀ i, (M (address i)).toInt = decoded A B C scale x y i := by
  have h : 0 < R := by omega
  let xs := arrays h x y
  let k := exponent A B C scale u v
  have hk : 1 ≤ k := by unfold k exponent; omega
  have len : xs.length = 2*R^d := length h x y
  obtain ⟨hw, hb⟩ := Words.dense hk len words
  obtain ⟨z, run, result⟩ := source A B C hp hR hx hy
  have run' : Run (Port.tape (R^d) xs) (1+xs.length) (compact (R^d))
      (Words.budget (R^d) k) (kernel A B C scale) Port.blank z (clock R d) := by
    rw [len]
    exact run
  obtain ⟨M, done, high⟩ := Port.execute (o := none) (a := 2) (b := 0)
    (Words.wide (le_refl (Words.budget (R^d) k))) (by simpa using len)
    run' True.intro hw hb (le_refl _)
  refine ⟨M, done, ?_⟩
  intro i
  have hi := offset_lt i
  have read := high (16+offset i) (by unfold compact; omega)
  rw [len, result i] at read
  exact read

theorem clock_bound (hR : 1 < R) (d : ℕ) :
    clock R d ≤ (batchFactor R + 644) * (d+1) * R^d := by
  have pos : 0 < R := by omega
  have hn : 1 ≤ R^d := Nat.one_le_pow _ _ pos
  have hd := fit_depth hR d
  have h := batchClock_bound pos d
  have hle : R^d ≤ (d+1)*R^d := by rw [Nat.succ_mul]; omega
  rw [clock, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 644]
  omega

end Close.Dense
