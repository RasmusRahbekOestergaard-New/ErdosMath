import Submission.Close.Assign.Joint

/-! The spare is an invariant tag coordinate. Its single table
entry translates both addresses, including their independent
header portions. -/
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

abbrev Suffix (A E U : Type) := (A × E) × U
abbrev Coordinate (P A E U : Type) := (P × Suffix A E U) × (P × A)
abbrev Data (T I P A E U : Type) := Seed T I P (Suffix A E U) A

variable {G T I K P A E U : Type}
    [AddCommGroup T] [AddCommGroup K] [AddCommGroup G] [Fintype G] [Fintype T] [Fintype I] [Fintype K]
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    (L : Plan T I) (μ : Motion G T I Plane) (q : Data T I P A E U)
    (d : K → Coordinate P A E U)

def lift (K : Type) [AddCommGroup K] (μ : Motion G T I Plane) :
    Motion G (T × K) I Plane where
  tag := μ.tag.prod 0
  move := μ.move

def spread (K : Type) (L : Plan T I) : Plan (T × K) I := fun t => L t.1

def spare (s : Finset (T × K)) : K :=
  if h : s.Nonempty then (pick s h).2 else 0

theorem spare_ok (t : T × K) : spare (Tiles.tags (lift K μ) t) = t.2 := by
  letI : DecidableEq (T × K) := Classical.typeDecidableEq _
  have ne : (Tiles.tags (lift K μ) t).Nonempty :=
    ⟨_,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
  rw [spare,dif_pos ne]
  obtain ⟨g,_,e⟩ := mem_image.mp (pick_mem _ ne)
  rw [← e]
  change t.2 + 0 = t.2
  rw [add_zero]

def decoder : Decoder P A E U (T × K) I where
  plan := spread K L
  weight := q.1
  off t := q.2.1 t.1
  spares s := ((d (spare s)).1.1,(d (spare s)).2.1)
  rowBias t := q.2.2.1 (t.1,none) + (d t.2).1.2
  rowCoeff t i := q.2.2.1 (t.1,some i)
  column t x := q.2.2.2 (t.1,x) + (d t.2).2.2
  approved _ _ := true

def board := (decoder L q d).board (lift K μ)

theorem rowBits (t : T × K) (x : X I) :
    (board L μ q d).rowBits (t,x) = Part.row.restrict L t.1 x := by
  funext j
  change (if source L t.1 j then false else x j) = _
  by_cases h : j.2 ∈ (L t.1 j.1).points <;>
    simp [source,Close.Histogram.Part.restrict,Histogram.select,Close.Histogram.Part.mask,h]

theorem colBits (t : T × K) (x : X I) :
    (board L μ q d).colBits (t,x) = Part.col.restrict L t.1 x := by
  funext j
  change (if source L t.1 j then x j else false) = _
  simp only [source,decide_eq_true_eq,Close.Histogram.Part.restrict,Histogram.select,Close.Histogram.Part.mask]
  split <;> simp_all

def put (x y : X I) (t : T) : X I :=
  fun j => if source L t j then y j else x j

theorem unpack (t : T × K) (x y : X I) :
    (board L μ q d).rowBits (t,put L x y t.1) = Part.row.restrict L t.1 x ∧
    (board L μ q d).colBits (t,put L x y t.1) = Part.col.restrict L t.1 y := by
  rw [← rowBits L μ q d t x,← colBits L μ q d t y]
  have e : (board L μ q d).mask t = source L t.1 := rfl
  constructor <;> funext j <;> cases h : source L t.1 j <;>
    simp [Board.rowBits,Board.colBits,e,put,h]

end Place
end Close.Assign
