import Submission.Close.Tensor.Group
import Submission.Close.Tensor.Modes

/-! All three color maps, both source weights, the target and every
supplier are transported by the same permutation of the small blocks. -/
noncomputable section
open scoped Classical
namespace Close.Color
open Close.Balance Face.Rows Face.Rows.Table

abbrev MatrixWord (d l : ℕ) (A : Type) := Ax d (Ax l A)
abbrev High (l : ℕ) (P A : Type) := Ax l P × Ax l A

variable {d l : ℕ} (e : Equiv.Perm (Cells d l))

def shuffle (A : Type) : Equiv.Perm (MatrixWord d l A) where
  toFun x i j := x (e (i,j)).1 (e (i,j)).2
  invFun x i j := x (e.symm (i,j)).1 (e.symm (i,j)).2
  left_inv x := by
    funext i j
    change x (e (e.symm (i,j))).1 (e (e.symm (i,j))).2 = x i j
    rw [e.apply_symm_apply]
  right_inv x := by
    funext i j
    change x (e.symm (e (i,j))).1 (e.symm (e (i,j))).2 = x i j
    rw [e.symm_apply_apply]

def permute (A : Type) [AddCommGroup A] :
    MatrixWord d l A ≃+ MatrixWord d l A where
  toEquiv := shuffle e A
  map_add' _ _ := rfl

def splitHigh (P A : Type) [AddCommGroup P] [AddCommGroup A] :
    Ax d (High l P A) ≃+ (MatrixWord d l P × MatrixWord d l A) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def permHigh (P A : Type) [AddCommGroup P] [AddCommGroup A] :
    Ax d (High l P A) ≃+ Ax d (High l P A) :=
  (splitHigh P A).trans (((permute e P).prodCongr (permute e A)).trans (splitHigh P A).symm)

namespace Transport
variable {Z U W : Type} [AddCommGroup Z] [AddCommGroup U] [AddCommGroup W]
    (p : Z ≃+ Z) (f : U ≃+ U) (g : W ≃+ W) (L : Table Z U W)

def table : Table Z U W where
  F x := f (L.F (p.symm x))
  G x := f (L.G (p.symm x))
  D x := f (L.D (p.symm x))
  FW x := g (L.FW (p.symm x))
  GW x := g (L.GW (p.symm x))
  DW x := g (L.DW (p.symm x))
  a x := L.a (p.symm x)
  b x := L.b (p.symm x)
  T := f.toAddMonoidHom.comp (L.T.comp p.symm.toAddMonoidHom)
  S := g.toAddMonoidHom.comp (L.S.comp p.symm.toAddMonoidHom)
  offset := f L.offset

theorem pass (z x y : Z) (u : U) :
    (table p f g L).pass (p z) (p x) (p y) (f u) ↔ L.pass z x y u := by
  simp only [Table.pass, Table.leftU, Table.rightU, Table.leftW, Table.rightW,
    Table.targetW, table, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply, ← map_add, f.injective.eq_iff, g.injective.eq_iff]

variable {H E : Type} [AddCommGroup H] [AddCommGroup E]
    (a : H ≃+ H) (b : E ≃+ E) (L' : Table (H × E) U W)

theorem entry (z : H × E) (r : Row H E U) (y : H) (j : E) :
    (table (a.prodCongr b) f g L').entry ((a.prodCongr b) z)
      ((a.prodCongr b) r.1, f r.2) (a y) (b j) = L'.entry z r y j := by
  let q := a.prodCongr b
  change (if (table q f g L').pass (q z) (q r.1 - q (y,j)) (q (y,j)) (f r.2)
    then (table q f g L').a (q r.1 - q (y,j)) * (table q f g L').b (q (y,j)) else 0) = _
  rw [← map_sub, if_congr (pass q f g L' z (r.1-(y,j)) (y,j) r.2) rfl rfl]
  simp only [Table.entry, table, AddEquiv.symm_apply_apply]

end Transport

variable {P A E U W V : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]

abbrev PackedGrid (d l : ℕ) (P A E U W : Type)
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W] :=
  Grid d (High l P A) (Ax l E) (Ax l U) (Ax l W)

abbrev PackedPos (d l : ℕ) (P A E : Type) := Position d (High l P A) (Ax l E)

def posPerm (P A E : Type) [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] :
    PackedPos d l P A E ≃+ PackedPos d l P A E :=
  (permHigh e P A).prodCongr (permute e E)

def rotated (L : PackedGrid d l P A E U W) :=
  Transport.table (posPerm e P A E) (permute e U) (permute e W) L

def bundleKey (key : V → Key (P × A) E U) (v : Ax l V) :
    Key (High l P A) (Ax l E) (Ax l U) :=
  ((((fun i => (key (v i)).1.1.1.1, fun i => (key (v i)).1.1.1.2),
    fun i => (key (v i)).1.1.2), fun i => (key (v i)).1.2),
    (fun i => (key (v i)).2.1, fun i => (key (v i)).2.2))

theorem bundle_head (key : V → Key (P × A) E U) (v : Ax l V) :
    head (bundleKey key v) = fun i => head (key (v i)) := rfl

theorem rotated_row (key : V → Key (P × A) E U) (v : MatrixWord d l V) :
    rows (bundleKey key) (shuffle e V v) =
      (posPerm e P A E (rows (bundleKey key) v).1, permute e U (rows (bundleKey key) v).2) := rfl

theorem rotated_col (key : V → Key (P × A) E U) (v : MatrixWord d l V) :
    cols (bundleKey key) (shuffle e V v) = permHigh e P A (cols (bundleKey key) v) := rfl

theorem rotated_entry (L : PackedGrid d l P A E U W)
    (key : V → Key (P × A) E U) (v : MatrixWord d l V) (z : PackedPos d l P A E)
    (j : MatrixWord d l E) :
    (rotated e L).entry (posPerm e P A E z) (rows (bundleKey key) (shuffle e V v))
      (cols (bundleKey key) (shuffle e V v)) (permute e E j) =
      L.entry z (rows (bundleKey key) v) (cols (bundleKey key) v) j :=
  Transport.entry (permute e U) (permute e W) (permHigh e P A) (permute e E)
    L z (rows (bundleKey key) v) (cols (bundleKey key) v) j

theorem rotated_sum [Fintype V] [Fintype E] (L : PackedGrid d l P A E U W)
    (key : V → Key (P × A) E U) (w : MatrixWord d l V → ℤ) (z : PackedPos d l P A E) :
    total (rotated e L) (bundleKey key) w (posPerm e P A E z) =
      total L (bundleKey key) (fun v => w (shuffle e V v)) z := by
  unfold total
  conv_lhs => rw [← Equiv.sum_comp (shuffle e V)]
  refine Finset.sum_congr rfl fun v _ => ?_
  conv_lhs => rw [← Equiv.sum_comp (permute e E).toEquiv]
  exact congrArg (fun r => w (shuffle e V v) * r) (Finset.sum_congr rfl fun j _ => rotated_entry e L key v z j)

end Close.Color
