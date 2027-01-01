import Submission.Close.Histogram.Supply
import Submission.Close.Draw.Uniform

/-! Uniformly sample a finite table. One common site map, one
tag offset, a row affine map and a final column coordinate. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Assign
open Finset Close.Physical Close.Physical.Nine Close.Histogram Close.Draw

variable {T I P Z A : Type} [Fintype I] [AddCommGroup P] [AddCommGroup Z] [AddCommGroup A]

abbrev X (I : Type) := Bits I Plane
abbrev Coeff (T I Z : Type) := T × Option (I × Plane) → Z
abbrev Seed (T I P Z A : Type) :=
  (I → P) × (T → P) × Coeff T I Z × (T × X I → A)

def header (w : I → P) (x : X I) := ∑ j, if x j then w j.1 else 0
def rest (d : Coeff T I Z) (t : T) (x : X I) :=
  (∑ j, if x j then d (t,some j) else 0) + d (t,none)

def row (q : Seed T I P Z A) (t : T) (x : X I) : P × Z :=
  (header q.1 x + q.2.1 t,rest q.2.2.1 t x)
def col (q : Seed T I P Z A) (t : T) (x : X I) : P × A :=
  (-header q.1 x + q.2.1 t,q.2.2.2 (t,x))

theorem header_add (a b : I → P) (x : X I) :
    header (a+b) x = header a x + header b x := by
  unfold header
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by cases h : x j <;> simp [h]

theorem rest_add (a b : Coeff T I Z) (t : T) (x : X I) :
    rest (a+b) t x = rest a t x + rest b t x := by
  have h : ∀ j, (if x j then (a+b) (t,some j) else 0) =
      (if x j then a (t,some j) else 0) + (if x j then b (t,some j) else 0) := by
    intro j
    cases e : x j <;> simp [e]
  unfold rest
  simp_rw [h,sum_add_distrib]
  rw [Pi.add_apply]
  abel

theorem row_add (a b : Seed T I P Z A) (t : T) (x : X I) :
    row (a+b) t x = row a t x + row b t x := by
  apply Prod.ext
  · change header (a.1+b.1) x + (a.2.1 t+b.2.1 t) =
      (header a.1 x + a.2.1 t) + (header b.1 x + b.2.1 t)
    rw [header_add]
    abel
  · exact rest_add _ _ t x

theorem col_add (a b : Seed T I P Z A) (t : T) (x : X I) :
    col (a+b) t x = col a t x + col b t x := by
  apply Prod.ext
  · change -header (a.1+b.1) x + (a.2.1 t+b.2.1 t) =
      (-header a.1 x + a.2.1 t) + (-header b.1 x + b.2.1 t)
    rw [header_add]
    abel
  · rfl

theorem header_counts (a : I → P) (x : X I) :
    header a x = ∑ i, population x i • a i := by
  rw [header,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [population,← sum_const, sum_filter]

theorem header_single (i : I) (a : P) (x : X I) :
    header (fun j => if j = i then a else 0) x = population x i • a := by
  rw [header_counts,Fintype.sum_eq_single i]
  · rw [if_pos rfl]
  · intro j h
    simp [h]

theorem bump (j : I × Plane) (t : T) (a : Z) (x : X I) :
    rest (fun k => if k = (t,some j) then a else 0) t x = if x j then a else 0 := by
  rw [rest,Fintype.sum_eq_single j]
  · simp
  · intro i h
    simp [h]

theorem bias (s t : T) (a : Z) (x : X I) :
    rest (fun k => if k = (t,none) then a else 0) s x = if s = t then a else 0 := by
  simp [rest]

end Close.Assign
