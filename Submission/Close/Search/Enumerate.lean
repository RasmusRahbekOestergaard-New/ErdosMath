import Submission.Word3.Rectangles
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Pairing

/-! An explicit enumeration of rational matrices. A failed parse is
treated as the zero formula and still tested entry by entry. The
enumeration is an offline construction for fixed alphabets. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Close.Search
open Word3 Finset

abbrev Form (A O B : Type) (k r : ℕ) := Table.Linear ℚ A O B k r

abbrev Data (A O B : Type) (k r : ℕ) :=
  (Fin r → (Fin k → A) → ℚ) × (Fin r → (Fin k → O) → ℚ) × (Fin r → (Fin k → B) → ℚ)

variable {A O B : Type} {k r : ℕ} (T : A → O → B → ℚ)

def Exact (k r : ℕ) := ∃ D : Form A O B k r, D.Represents T
def Short (R : ℕ) := ∃ k, 0 < k ∧ Exact T k (R^k)

def pack (D : Form A O B k r) : Data A O B k r := (D.left,D.out,D.right)

variable [Fintype A] [Fintype O] [Fintype B]

def verify (D : Form A O B k r) : Bool :=
  decide (∀ (a : Fin k → A) (o : Fin k → O) (b : Fin k → B),
    (∏ j, T (a j) (o j) (b j)) = ∑ i, D.left i a * D.out i o * D.right i b)

theorem verify_iff (D : Form A O B k r) : verify T D = true ↔ D.Represents T := by
  unfold verify
  rw [decide_eq_true_eq]
  rfl

variable [Encodable A] [Encodable O] [Encodable B]

def decode (A O B : Type) [Fintype A] [Fintype O] [Fintype B]
    [Encodable A] [Encodable O] [Encodable B] (k r code : ℕ) : Form A O B k r :=
  match (Encodable.decode code : Option (Data A O B k r)) with
  | some w => ⟨w.1,w.2.1,w.2.2⟩
  | none => ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩

theorem unpack (D : Form A O B k r) :
    decode A O B k r (Encodable.encode (pack D)) = D := by
  rw [decode,Encodable.encodek]
  rfl

def period (s : ℕ) := (Nat.unpair s).1 + 1
def proposal (A O B : Type) [Fintype A] [Fintype O] [Fintype B]
    [Encodable A] [Encodable O] [Encodable B] (R s : ℕ) :
    Form A O B (period s) (R^period s) :=
  decode A O B (period s) (R^period s) (Nat.unpair s).2

def trial (R s : ℕ) := verify T (proposal A O B R s)

theorem succeeds (R : ℕ) : Short T R ↔ ∃ s, trial T R s = true := by
  constructor
  · rintro ⟨k,hk,D,h⟩
    cases k with
    | zero => exact (Nat.lt_irrefl _ hk).elim
    | succ k =>
      refine ⟨Nat.pair k (Encodable.encode (pack D)),?_⟩
      unfold trial proposal period
      rw [Nat.unpair_pair]
      exact (congrArg (verify T) (unpack D)).trans ((verify_iff T D).mpr h)
  · rintro ⟨s,h⟩
    exact ⟨period s,Nat.succ_pos _,proposal A O B R s,(verify_iff T _).mp h⟩

structure Result (R : ℕ) where
  k : ℕ
  pos : 0 < k
  data : Form A O B k (R^k)
  correct : data.Represents T

/-- Search over the power and its three rational tables in one natural
number. The termination witness specifies no coefficients or exponents. -/
def generate (R : ℕ) (h : Short T R) : Result T R :=
  let success := (succeeds T R).mp h
  let i := Nat.find success
  ⟨period i,Nat.succ_pos _,proposal A O B R i,
    (verify_iff T _).mp (Nat.find_spec success)⟩

end Close.Search
