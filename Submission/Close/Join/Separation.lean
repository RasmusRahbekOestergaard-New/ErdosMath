import Submission.Close.Join.Payout

/-! Separate the two records of a batch. In particular the right key
is independent of both the left position and the missing digits. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Join.Sheet
open Close.Color Face.Rows Face.Rows.Table BOne.Mixed BOne.Arrays Finset

variable {H E U W D : Type} {F V : D → Type} {l J d : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype H] [Fintype E] [Fintype U] [Fintype W]
    (S : Sheet l J H E U D F V) (L : Grid d H E U W)

abbrev Label (d : ℕ) (H E U : Type) := Row (Ax d H) (Ax d E) (Ax d U)
abbrev MatchKey (d : ℕ) (H E U W : Type) := Label d H E U × Ax d W

def rowOf {Z : Type} (r : Z → Row H E U) (a : Ax d Z) : Label d H E U :=
  ((fun i => (r (a i)).1.1,fun i => (r (a i)).1.2),fun i => (r (a i)).2)

variable {t : Ax d D}

def part (t : Ax d D) (a : Family F t) := rowOf S.partialRow (pair F t a)
def rest (t : Ax d D) (v : Family V t) := rowOf S.otherRow (pair V t v)
def old (t : Ax d D) (v : Family V t) := rowOf S.receiver (pair V t v)
def rhs (t : Ax d D) (v : Family V t) (j : Ax d E) : Position d H E :=
  (S.supplier ∘ pair V t v,j)

def eligible (t : Ax d D) (v : Family V t) :=
  (∀ i, S.keep (pair V t v i) = true) ∧
    (S.old t v).2 = L.targetU (S.old t v).1

def lhsKey (t : Ax d D) (a : Family F t) (x : Position d H E) :=
  L.leftKey x (S.part t a)

def rhsKey (t : Ax d D) (v : Family V t) (j : Ax d E) :=
  L.rightKey (S.old t v).1 (S.rhs t v j) (S.rest t v)

theorem eligible_of_useful (t : Ax d D) (a : Family F t) (v : Family V t)
    (h : S.useful L (word t a v)) : S.eligible L t v :=
  ⟨fun i => (h.1 i).1,h.2.2⟩

theorem match_iff (t : Ax d D) (a : Family F t) (v : Family V t)
    (x : Position d H E) (j : Ax d E) :
    S.lhsKey L t a x = S.rhsKey L t v j ↔
      x = (row (S.target (word t a v))).1 - S.rhs t v j ∧
      L.pass (row (S.source (word t a v))).1 x (S.rhs t v j)
        (row (S.target (word t a v))).2 := by
  rw [lhsKey,rhsKey,L.join_iff,eq_sub_iff_add_eq]
  rfl

def deposit (T : ℕ) (t : Ax d D) (a : Family F t) (v : Family V t)
    (x : Position d H E) (j : Ax d E) (o : Fin (Requests d H E)) :=
  if S.useful L (word t a v) then
    delta (addr (S.source (word t a v))) (S.coeff T t * (L.a x * L.b (S.rhs t v j))) o
  else 0

def transfer (T : ℕ) (t : Ax d D) (a : Family F t) (v : Family V t)
    (j : Ax d E) (o : Fin (Requests d H E)) :=
  ∑ x, if S.lhsKey L t a x = S.rhsKey L t v j then S.deposit L T t a v x j o else 0

theorem one_hit (T : ℕ) (t : Ax d D) (a : Family F t) (v : Family V t)
    (j : Ax d E) (o : Fin (Requests d H E)) :
    S.transfer L T t a v j o =
    if S.useful L (word t a v) then
      delta (addr (S.source (word t a v))) (S.coeff T t *
        L.entry (S.old t v).1 (row (S.target (word t a v))) (S.rhs t v j).1 j) o
    else 0 := by
  let r := row (S.target (word t a v))
  let y := S.rhs t v j
  let z := (S.old t v).1
  have ry : (y.1,j) = y := rfl
  have rx : (row (S.source (word t a v))).1 = z := rfl
  unfold transfer
  simp_rw [S.match_iff]
  rw [sum_eq_single (r.1-y)]
  · simp only [rx,Table.entry]
    change (if r.1-y = r.1-y ∧ L.pass z (r.1-y) y r.2 then
      S.deposit L T t a v (r.1-y) j o else 0) =
      if S.useful L (word t a v) then
        delta (addr (S.source (word t a v))) (S.coeff T t *
          (if L.pass z (r.1-(y.1,j)) (y.1,j) r.2 then L.a (r.1-(y.1,j))*L.b (y.1,j) else 0)) o
      else 0
    rw [ry]
    by_cases ok : L.pass z (r.1-y) y r.2 <;> simp [ok,deposit,delta] <;> rfl
  · intro x _ h
    exact if_neg fun eq => h eq.1
  · simp

theorem one_word (T : ℕ) (t : Ax d D) (a : Family F t) (v : Family V t)
    (o : Fin (Requests d H E)) :
    (if S.eligible L t v then ∑ j, S.transfer L T t a v j o else 0) =
      S.pay L T (word t a v) o := by
  simp_rw [S.one_hit]
  by_cases h : S.useful L (word t a v)
  · rw [if_pos (S.eligible_of_useful L t a v h),pay,if_pos h]
    by_cases index : o = addr (S.source (word t a v))
    · simp only [if_pos h,delta,if_pos index,contents,mul_sum]
      rfl
    · simp [h,delta,index]
  · simp [h,pay]

end Close.Join.Sheet
