import Submission.Close.Tensor.Linear
import Submission.BOne.Prefix

/-! The rank index is padded once to dominate the three alphabet sizes.
Padding never changes an entry. Denominators are cleared separately for
the three matrices and the scale used by the decoder is their product. -/
noncomputable section
open scoped Classical
namespace Close.Tensor
open Word3 Word3.IntegerTable Word3.Denom

variable {A C B : Type} {r R k d : ℕ} {T : Tensor A C B}

def padRank (D : Table.Linear ℚ A C B k r) : Table.Linear ℚ A C B k (r+1) where
  left := Fin.cons (α := fun _ => (Fin k → A) → ℚ) (fun _ => 0) D.left
  out := Fin.cons (α := fun _ => (Fin k → C) → ℚ) (fun _ => 0) D.out
  right := Fin.cons (α := fun _ => (Fin k → B) → ℚ) (fun _ => 0) D.right

theorem padRank_correct {D : Table.Linear ℚ A C B k r} (h : D.Represents T) :
    (padRank D).Represents T := by
  intro a c b
  rw [h a c b, Fin.sum_univ_succ]
  simp [padRank]

theorem widen {D : Table.Linear ℚ A C B k r} (h : D.Represents T) (hr : r ≤ R) :
    ∃ E : Table.Linear ℚ A C B k R, E.Represents T := by
  induction hr with
  | refl => exact ⟨D, h⟩
  | step _ ih =>
    obtain ⟨E, e⟩ := ih
    exact ⟨padRank E, padRank_correct e⟩

variable [Fintype A] [Fintype C] [Fintype B]

def radix (A C B : Type) [Fintype A] [Fintype C] [Fintype B] (k r : ℕ) :=
  max 2 (max r (max (Fintype.card (Fin k → A))
    (max (Fintype.card (Fin k → C)) (Fintype.card (Fin k → B)))))

theorem radix_gt (k r : ℕ) : 1 < radix A C B k r := by
  unfold radix
  omega

/-- Explicit index embedding. All these tables are finite compile-time data. -/
def address (A : Type) [Fintype A] {R : ℕ} (h : Fintype.card A ≤ R) : A ↪ Fin R :=
  (Fintype.equivFin A).toEmbedding.trans (Fin.castLEEmb h)

theorem integerize {D : Table.Linear ℚ A C B k r} (h : D.Represents T)
    (h0 : r ≤ R) (ha : Fintype.card (Fin k → A) ≤ R)
    (hc : Fintype.card (Fin k → C) ≤ R) (hb : Fintype.card (Fin k → B) ≤ R) :
    ∃ S : Square (Fin k → A) (Fin k → C) (Fin k → B) R, S.Valid (Table.lift T) := by
  obtain ⟨E, he⟩ := widen h h0
  obtain ⟨S, valid, _⟩ := square he (address _ ha) (address _ hc) (address _ hb)
  exact ⟨S, valid⟩

theorem integerize_auto {D : Table.Linear ℚ A C B k r} (h : D.Represents T) :
    ∃ S : Square (Fin k → A) (Fin k → C) (Fin k → B) (radix A C B k r),
      S.Valid (Table.lift T) := by
  apply integerize h <;> unfold radix <;> omega

/-- Using concrete width-one alphabets is convenient for a word-processor
interface that receives an arbitrary vector, including all non-product vectors. -/
def single (A : Type) : A ↪ (Fin 1 → A) where
  toFun a _ := a
  inj' _ _ h := congrFun h 0

def reindex (S : Square (Fin 1 → A) (Fin 1 → C) (Fin 1 → B) R) :
    Square A C B R where
  ia := (single A).trans S.ia
  ib := (single B).trans S.ib
  ic := (single C).trans S.ic
  left := S.left
  right := S.right
  out := S.out
  scale := S.scale
  pos := S.pos

theorem reindex_valid {S : Square (Fin 1 → A) (Fin 1 → C) (Fin 1 → B) R}
    (h : S.Valid (Table.lift T)) : (reindex S).Valid T := by
  intro a c b
  have e := h (single A a) (single C c) (single B b)
  simpa [Table.lift, reindex, single] using! e

namespace Block
variable {P I O J K V F : Type} [Add V] [Fintype V] [Fintype F]
    [Fintype I] [Fintype J] [Fintype K] [Fintype P] [Fintype O]
    (M : Block P I O J K V) (u : Transform V F)

include u in
/-- Complete finite fallback, with no spectral or rank premise. -/
theorem direct_square :
    ∃ R, 1 < R ∧ ∃ S : Square ((P × J) × V) (I × O) (K × V) R, S.Valid M.raw := by
  have h := (M.explicit u).power_correct 1
  rw [M.explicit_correct u] at h
  obtain ⟨S, valid⟩ := integerize_auto h
  exact ⟨_, radix_gt _ _, reindex S, reindex_valid valid⟩

/-- Short decompositions at an arbitrary bundle size use exactly the same
integer transform and decoder. No claim about their existence is needed
for the finite construction above. -/
theorem compressed_square {D : Table.Linear ℚ (F × I × J) (I × O) (F × K) k r}
    (h : D.Represents (M.shared u)) :
    ∃ S : Square (Fin k → (P × J) × V) (Fin k → I × O) (Fin k → K × V)
      (radix ((P × J) × V) (I × O) (K × V) k r), S.Valid (Table.lift M.raw) :=
  integerize_auto (M.absorb u h)

end Block
end Close.Tensor
