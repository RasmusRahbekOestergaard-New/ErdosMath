import Submission.Close.Tensor.Shuffle

noncomputable section
open scoped Classical
namespace Close.Color
open Balance Face Face.Kernel

/-- Physical decoding of one small block. Even if orbit names are reused,
the high header is part of the orbit key. Zero label differences between
distinct physical points are allowed. -/
structure Layout (P A E U V G O : Type) [AddCommGroup G] where
  key : V → Key (P × A) E U
  orbit : V → O
  label : V → G
  gen : ℕ → AddSubgroup G

theorem all_cells {d l : ℕ} (e : Equiv.Perm (Cells d l)) (p q : Cells d l → Prop) :
    (∀ i j, p (e (i,j)) ∧ q (e (i,j))) ↔ (∀ t, p t) ∧ ∀ t, q t := by
  constructor
  · intro h
    have all (t : Cells d l) : p t ∧ q t := by
      obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective t
      exact h i j
    exact ⟨fun t => (all t).1, fun t => (all t).2⟩
  · exact fun h i j => ⟨h.1 _, h.2 _⟩

namespace Layout
variable {P A E U V G O : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup G]
    {d l J c T b : ℕ} (S : Layout P A E U V G O)

def same (x y : V) := head (S.key x) = head (S.key y) ∧ S.orbit x = S.orbit y

def related (x y : MatrixWord d l V) :=
  ∀ t : Cells d l, S.same (x t.1 t.2) (y t.1 t.2)

def levels (J : ℕ) (x y : MatrixWord d l V) (t : Cells d l) :=
  level S.gen J (S.label (y t.1 t.2) - S.label (x t.1 t.2))

theorem self (v : MatrixWord d l V) : S.related v v := fun _ => ⟨rfl,rfl⟩

theorem levels_zero (J : ℕ) (v : MatrixWord d l V) (t : Cells d l) :
    S.levels J v v t = 0 := by simp [levels]

def coefficient (J T : ℕ) (x y : MatrixWord d l V) : ℤ :=
  if S.related x y then K J T (S.levels J x y) else 0

variable [Fintype G] [Fintype V]

def groups (l J c : ℕ) :
    Groups (Ax l P) (Ax l A) (Ax l E) (Ax l U) (Ax l V) (Mode l J c)
      (Ax l (O × Finset G)) where
  key := bundleKey S.key
  view m v i := (S.orbit (v i), coset S.gen (m.val i).val (S.label (v i)))

theorem one_group (pos : 0 < b) (m : Mode l J c) (x y : Ax l V) :
    (S.groups l J c).pay pos ((S.groups l J c).code pos m x) y =
      if ∀ i, S.same (x i) (y i) ∧
        level S.gen J (S.label (y i) - S.label (x i)) ≤ (m.val i).val then 1 else 0 := by
  rw [Groups.pay_eq]
  simp only [groups, bundle_head, same, funext_iff, Prod.mk.injEq,
    coset_test, forall_and, and_assoc]

def route (pos : 0 < b) (f : Cells d l → Fin J) (nz : B T f ≠ 0)
    (v : MatrixWord d l V) : Ax d ((S.groups l J (cap T d l J)).Output b) :=
  fun i => (S.groups l J (cap T d l J)).code pos (axis f nz i) (shuffle (perm f) V v i)

theorem routed (pos : 0 < b) (f : Cells d l → Fin J) (nz : B T f ≠ 0)
    (v y : MatrixWord d l V) :
    mass ((S.groups l J (cap T d l J)).pay pos) (S.route pos f nz v)
        (shuffle (perm f) V y) =
      if S.related v y ∧ inside (S.levels J v y) f then 1 else 0 := by
  unfold mass route
  simp_rw [S.one_group]
  rw [filter_product]
  have e := all_cells (perm f)
    (fun t => S.same (v t.1 t.2) (y t.1 t.2))
    (fun t => S.levels J v y t ≤ (f t).val)
  change (if ∀ i j, S.same (v (perm f (i,j)).1 (perm f (i,j)).2)
        (y (perm f (i,j)).1 (perm f (i,j)).2) ∧
        S.levels J v y (perm f (i,j)) ≤ (f (perm f (i,j))).val
      then ∏ _ : Fin d, (1:ℤ) else 0) = _
  simp only [e, Finset.prod_const_one, related, inside]
  congr 1 <;> exact Subsingleton.elim _ _

/-- Only nonzero polynomial coefficients need a query. -/
def weight (pos : 0 < b) (T : ℕ) (v : MatrixWord d l V)
    (f : Cells d l → Fin J) (y : MatrixWord d l V) : ℤ :=
  if nz : B T f ≠ 0 then
    mass ((S.groups l J (cap T d l J)).pay pos) (S.route pos f nz v)
      (shuffle (perm f) V y) else 0

theorem expand (pos : 0 < b) (hJ : 0 < J) (T : ℕ) (v y : MatrixWord d l V) :
    (∑ f : Cells d l → Fin J, B T f * S.weight pos T v f y) = S.coefficient J T v y := by
  have levels_le (t : Cells d l) : S.levels J v y t ≤ J := level_le S.gen J _
  unfold coefficient
  by_cases eq : S.related v y
  · rw [if_pos eq, expansion hJ T _ levels_le]
    refine Finset.sum_congr (by ext f; simp) fun f _ => ?_
    unfold weight
    split
    · rw [S.routed]
      simp [eq, mul_ite]
    · rename_i hn
      simp [not_not.mp hn]
  · rw [if_neg eq]
    apply Finset.sum_eq_zero
    intro f _
    unfold weight
    split
    · rw [S.routed]
      simp [eq]
    · simp

end Layout
end Close.Color
