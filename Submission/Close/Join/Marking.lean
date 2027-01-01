import Submission.Close.Join.Reuse
import Submission.Close.Layer.Concrete

/-! Use the logical keys themselves as the input to the fixed physical
encoding. Every block of l keys is identified with one join letter.
This equivalence reindexes the suppliers without any multiplicity. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Color
open Close.Join Close.Join.Sheet Face.Rows Face.Rows.Table Close.Balance Finset

abbrev Atom (P A E U : Type) := Key (P × A) E U
abbrev Bundle (l : ℕ) (P A E U : Type) := Key (High l P A) (Ax l E) (Ax l U)

structure Marking (P A E U G O : Type) [AddCommGroup G] where
  orbit : Atom P A E U → O
  label : Atom P A E U → G
  gen : ℕ → AddSubgroup G

namespace Marking
variable {P A E U W G O : Type} {l J d : ℕ}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [AddCommGroup G] [Fintype G] [Fintype P] [Fintype A] [Fintype E] [Fintype U] [Fintype W]
    (M : Marking P A E U G O)

def layout : Layout P A E U (Atom P A E U) G O := ⟨id,M.orbit,M.label,M.gen⟩

def split (p : Bundle l P A E U) : Ax l (Atom P A E U) :=
  Address.digit (p.1.1,p.2) p.1.2

def bundle (l : ℕ) (P A E U : Type) :
    Ax l (Atom P A E U) ≃ Bundle l P A E U where
  toFun := bundleKey id
  invFun := split
  left_inv _ := rfl
  right_inv _ := rfl

def assemble (d l : ℕ) (P A E U : Type) :
    MatrixWord d l (Atom P A E U) ≃ Ax d (Bundle l P A E U) where
  toFun v i := bundle l P A E U (v i)
  invFun v i := split (v i)
  left_inv _ := rfl
  right_inv _ := rfl

def relation (x y : Bundle l P A E U) := ∀ i, M.layout.same (split x i) (split y i)

def profile (J : ℕ) (x y : Bundle l P A E U) : Pattern l J :=
  fun i => ⟨level M.gen J (M.label (split y i) - M.label (split x i)),
    Nat.lt_succ_of_le (level_le M.gen J _)⟩

def merge (v : MatrixWord d l (Atom P A E U)) := assemble d l P A E U v

theorem relation_iff (x y : MatrixWord d l (Atom P A E U)) :
    M.layout.related x y ↔ linked M.relation (merge x) (merge y) := by
  exact ⟨fun h i j => h (i,j),fun h t => h t.1 t.2⟩

theorem coeff_eq (J T : ℕ) (x y : MatrixWord d l (Atom P A E U)) :
    M.layout.coefficient J T x y =
      coefficient M.relation (M.profile J) T (merge x) (merge y) := by
  unfold Layout.coefficient coefficient
  by_cases h : M.layout.related x y
  · rw [if_pos h,if_pos ((M.relation_iff x y).mp h)]
    rfl
  · rw [if_neg h,if_neg (mt (M.relation_iff x y).mpr h)]

theorem diagonal (J T : ℕ) (ht : 0 < T) (v : MatrixWord d l (Atom P A E U)) :
    coefficient M.relation (M.profile J) T (merge v) (merge v) = 1 := by
  rw [← M.coeff_eq,Layout.coefficient,if_pos (M.layout.self v),
    show M.layout.levels J v v = fun _ => 0 from funext (M.layout.levels_zero J v)]
  exact Face.Kernel.origin J ht

theorem reindex (L : PackedGrid d l P A E U W) (J g : ℕ)
    (v : MatrixWord d l (Atom P A E U)) :
    M.layout.combined J g L v =
      L.mixed row col (coefficient M.relation (M.profile J) (g*d) (merge v)) (merge v) := by
  unfold Layout.combined Table.mixed
  refine Fintype.sum_equiv (assemble d l P A E U) _ _ ?_
  intro i
  rw [M.coeff_eq]
  rfl

def requestAt (L : PackedGrid d l P A E U W) (o : Fin (Address.count l P A E d)) :=
  Address.list id L o

def answerAt (L : PackedGrid d l P A E U W) (o : Fin (Address.count l P A E d)) :=
  let a := (numbering (Address l P A E) d).symm o
  L.answer (Address.point a) (Address.right a)

theorem address (L : PackedGrid d l P A E U W) (o : Fin (Address.count l P A E d)) :
    addr (merge (requestAt L o)) = o :=
  (numbering (Address l P A E) d).apply_symm_apply o

theorem required (L : PackedGrid d l P A E U W) (o : Fin (Address.count l P A E d)) :
    receives L (merge (requestAt L o)) := rfl

variable {D : Type} {F V : D → Type} [Fintype D]
    [∀ i, Fintype (F i)] [∀ i, Fintype (V i)]
    (S : Sheet l J (High l P A) (Ax l E) (Ax l U) D F V)

def Complete (S : Sheet l J (High l P A) (Ax l E) (Ax l U) D F V) :=
  S.Exact M.relation (M.profile J)

theorem corrected (e : M.Complete S) (L : PackedGrid d l P A E U W)
    (g : ℕ) (ht : 0 < g*d) (o : Fin (Address.count l P A E d)) :
    M.layout.mixedTable J g id L o - S.deduction L (g*d) o = answerAt L o := by
  have a := S.recover_table L e (g*d) (merge (requestAt L o)) (required L o)
    (M.diagonal J (g*d) ht _)
  rw [address,← M.reindex] at a
  exact a

end Marking
end Close.Color
