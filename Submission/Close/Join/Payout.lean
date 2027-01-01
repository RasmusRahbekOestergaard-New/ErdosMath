import Submission.Close.Join.Sheet

/-! The output index is computed from the receiver row and its recovered
old source. No index of a pair of input positions is ever stored. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Join.Sheet
open Color Face.Rows Face.Rows.Table BOne.Arrays Finset

abbrev Target (H E : Type) := (H × E) × H
abbrev Requests (d : ℕ) (H E : Type) [Fintype H] [Fintype E] :=
  Fintype.card (Target H E)^d

variable {H E U W D : Type} {F V : D → Type} {l J d : ℕ}
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype H] [Fintype E] [Fintype U] [Fintype W]
    (S : Sheet l J H E U D F V) (L : Grid d H E U W)

def row (v : Ax d (Key H E U)) := Color.rows id v
def col (v : Ax d (Key H E U)) := Color.cols id v

def addr (v : Ax d (Key H E U)) : Fin (Requests d H E) :=
  numbering (Target H E) d (fun i => ((v i).1.1,(v i).2))

def receives (v : Ax d (Key H E U)) := (row v).2 = L.targetU (row v).1

theorem same (x y : Ax d (Key H E U)) (hx : receives L x) (hy : receives L y)
    (eq : addr x = addr y) : x = y := by
  have e : (fun i => ((x i).1.1,(x i).2)) = (fun i => ((y i).1.1,(y i).2)) :=
    (numbering (Target H E) d).injective eq
  have p (i) : (x i).1.1 = (y i).1.1 := congrArg (fun z : Target H E => z.1) (congrFun e i)
  have z : (row x).1 = (row y).1 :=
    Prod.ext (funext fun i => congrArg Prod.fst (p i)) (funext fun i => congrArg Prod.snd (p i))
  have front : (row x).2 = (row y).2 := hx.trans ((congrArg L.targetU z).trans hy.symm)
  funext i
  exact Prod.ext (Prod.ext (p i) (congrFun front i)) (congrArg (fun z : Target H E => z.2) (congrFun e i))

def contents (x y : Ax d (Key H E U)) :=
  ∑ j, L.entry (row x).1 (row y) (col y) j

def useful (z : Ax d (PairLetter F V)) :=
  S.admitted z ∧ S.source z ≠ S.target z ∧ receives L (S.source z)

def pay (T : ℕ) (z : Ax d (PairLetter F V)) (o : Fin (Requests d H E)) :=
  if S.useful L z then delta (addr (S.source z))
    (S.coeff T (fun i => (z i).1) * contents L (S.source z) (S.target z)) o else 0

theorem pay_at (T : ℕ) (z : Ax d (PairLetter F V)) (x : Ax d (Key H E U))
    (hx : receives L x) :
    S.pay L T z (addr x) =
      if S.admitted z ∧ S.source z = x ∧ S.target z ≠ x
      then S.coeff T (fun i => (z i).1) * contents L x (S.target z) else 0 := by
  by_cases h : S.useful L z
  · rw [pay,if_pos h,delta]
    have e : addr x = addr (S.source z) ↔ S.source z = x :=
      ⟨fun h' => (same L x _ hx h.2.2 h').symm,fun h' => congrArg addr h'.symm⟩
    by_cases eq : S.source z = x
    · have ne : S.target z ≠ x := eq ▸ Ne.symm h.2.1
      simp [e,eq,h.1,ne]
    · simp [e,eq]
  · rw [pay,if_neg h,if_neg]
    rintro ⟨a,rfl,b⟩
    exact h ⟨a,b.symm,hx⟩

variable [Fintype D] [∀ i, Fintype (F i)] [∀ i, Fintype (V i)]
    {rel : Key H E U → Key H E U → Prop}
    {shape : Key H E U → Key H E U → Pattern l J}

def deduction (T : ℕ) (o : Fin (Requests d H E)) :=
  ∑ z : Ax d (PairLetter F V), S.pay L T z o

def coefficient (rel : Key H E U → Key H E U → Prop)
    (shape : Key H E U → Key H E U → Pattern l J) (T : ℕ)
    (x y : Ax d (Key H E U)) : ℤ :=
  if linked rel x y then score shape T x y else 0

theorem survivors (e : S.Exact rel shape) (T : ℕ)
    (x : Ax d (Key H E U)) (hx : receives L x) :
    S.deduction L T (addr x) =
      ∑ y ∈ univ.erase x, coefficient rel shape T x y * contents L x y := by
  let old := (univ : Finset (Ax d (PairLetter F V))).filter fun z =>
    S.admitted z ∧ S.source z = x ∧ S.target z ≠ x
  let wanted := (univ.erase x).filter fun y => linked rel x y
  have condition (z) :
      z ∈ old ↔ S.admitted z ∧ S.source z = x ∧ S.target z ≠ x := by simp [old]
  have hit (y) : y ∈ wanted ↔ y ≠ x ∧ linked rel x y := by simp [wanted]
  unfold deduction
  simp_rw [S.pay_at L T _ x hx]
  conv_lhs => rw [← sum_filter]
  calc
    _ = ∑ y ∈ wanted, score shape T x y * contents L x y := by
      apply sum_bij (fun z _ => S.target z)
      · intro z hz
        obtain ⟨ok,eq,ne⟩ := (condition z).mp hz
        exact (hit _).mpr ⟨ne,eq ▸ e.pair z ok⟩
      · intro z hz w hw he
        obtain ⟨a,b,_⟩ := (condition z).mp hz
        obtain ⟨c,d',_⟩ := (condition w).mp hw
        exact e.inject z w a c (b.trans d'.symm) he
      · intro y hy
        obtain ⟨ne,h⟩ := (hit y).mp hy
        obtain ⟨z,a,b,c⟩ := e.encode x y h
        exact ⟨z,(condition _).mpr ⟨a,b,by rw [c]; exact ne⟩,c⟩
      · intro z hz
        obtain ⟨a,b,_⟩ := (condition z).mp hz
        rw [e.weight z a,b]
    _ = _ := by
      rw [show wanted = (univ.erase x).filter (fun y => linked rel x y) from rfl,sum_filter]
      simp only [coefficient,ite_mul,zero_mul]

theorem recover_table (e : S.Exact rel shape) (T : ℕ)
    (x : Ax d (Key H E U)) (hx : receives L x) (diag : coefficient rel shape T x x = 1) :
    L.mixed row col (coefficient rel shape T x) x - S.deduction L T (addr x) =
      L.answer (row x).1 (col x) := by
  rw [S.survivors L e T x hx]
  change (∑ y, coefficient rel shape T x y * contents L x y) - _ = _
  rw [← sum_erase_add univ (fun y => coefficient rel shape T x y * contents L x y) (mem_univ x),
    diag,one_mul,add_sub_cancel_left]
  have eq : row x = ((row x).1,L.targetU (row x).1) := Prod.ext rfl hx
  unfold contents
  exact (congrArg (fun r => ∑ j, L.entry (row x).1 r (col x) j) eq).trans (L.read_origin _ _)

end Close.Join.Sheet
