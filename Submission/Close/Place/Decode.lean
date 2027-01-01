import Submission.Close.Place.Spare

/-! A word reads the exact translated row and column used in
the image argument. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Assign
open Finset Close.Physical Close.Physical.Nine Close.Histogram Close.Draw

open Close.Color
namespace Place

variable {G T I K P A E U : Type}
    [AddCommGroup T] [AddCommGroup K] [AddCommGroup G] [Fintype G] [Fintype T] [Fintype I] [Fintype K]
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    (L : Plan T I) (μ : Motion G T I Plane) (q : Data T I P A E U)
    (d : K → Coordinate P A E U)

def packRow : (P × Suffix A E U) →+ R P A E U where
  toFun x := Tiles.insert x.1 x.2
  map_zero' := rfl
  map_add' _ _ := rfl

def pack : Coordinate P A E U ≃ Atom P A E U where
  toFun z := (packRow z.1,z.2)
  invFun z := ((z.1.1.1.1,((z.1.1.1.2,z.1.1.2),z.1.2)),z.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem linear (t : T × K) (x : X I) :
    (board L μ q d).linear (t,x) =
      let y := (board L μ q d).rowBits (t,x)
      packRow (header q.1 y,∑ j, if y j then q.2.2.1 (t.1,some j) else 0) := by
  let y := (board L μ q d).rowBits (t,x)
  let v := fun j : I × Plane => (q.1 j.1,q.2.2.1 (t.1,some j))
  have a : (board L μ q d).linear (t,x) =
      packRow (∑ j, if y j then v j else 0) := by
    rw [Board.linear,map_sum]
    refine sum_congr rfl fun j _ => ?_
    change (if y j then packRow (v j) else 0) = packRow (if y j then v j else 0)
    cases h : y j <;> simp
  rw [a]
  have e : (∑ j, if y j then v j else 0) =
      (header q.1 y,∑ j, if y j then q.2.2.1 (t.1,some j) else 0) := by
    apply Prod.ext
    · rw [Prod.fst_sum,header]
      exact sum_congr rfl fun j _ => by cases h : y j <;> rfl
    · rw [Prod.snd_sum]
      exact sum_congr rfl fun j _ => by cases h : y j <;> rfl
  rw [e]

theorem first (t : T × K) (x : X I) :
    (board L μ q d).row (t,x) =
      packRow (row q t.1 ((board L μ q d).rowBits (t,x)) + (d t.2).1) := by
  rw [Board.row,linear]
  let y := (board L μ q d).rowBits (t,x)
  let u := ∑ j, if y j then q.2.2.1 (t.1,some j) else 0
  change packRow (header q.1 y,u) +
    packRow (q.2.1 t.1 + (d (spare (Tiles.tags (lift K μ) t))).1.1,
      q.2.2.1 (t.1,none) + (d t.2).1.2) =
    packRow ((header q.1 y + q.2.1 t.1,u + q.2.2.1 (t.1,none)) + (d t.2).1)
  rw [spare_ok,← map_add]
  apply congrArg
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,add_assoc]

theorem second (t : T × K) (x : X I) :
    (board L μ q d).col (t,x) =
      col q t.1 ((board L μ q d).colBits (t,x)) + (d t.2).2 := by
  let y := (board L μ q d).colBits (t,x)
  change (-header q.1 y + q.2.1 t.1 + (d (spare (Tiles.tags (lift K μ) t))).2.1,
    q.2.2.2 (t.1,y) + (d t.2).2.2) = _
  rw [spare_ok] <;> rfl

theorem decodes (t : T) (k : K) {x y : X I} (hx : x ∈ Part.row.pool L t)
    (hy : y ∈ Part.col.pool L t) :
    let z := ((t,k),put L x y t)
    (board L μ q d).valid z ∧
      (board L μ q d).index z = pack ((row q t x,col q t y) + d k) := by
  have a := Part.row.good L t hx
  have b := Part.col.good L t hy
  have u := unpack L μ q d (t,k) x y
  change _ = Part.row.restrict L t x ∧ _ = Part.col.restrict L t y at u
  rw [a.2.1,b.2.1] at u
  dsimp only
  constructor
  · unfold Board.valid Board.oldOK Board.newOK
    rw [u.1,u.2]
    change decide (fair L t x ∧ true = true) = true ∧ decide (prescribed L t y) = true
    rw [decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨⟨(Part.fair_iff L t x).mpr a.1,rfl⟩,(Part.prescribed_iff L t y).mpr b.1⟩
  · rw [Board.index,first,second,u.1,u.2] <;> rfl

end Place
end Close.Assign
