import Submission.Close.Layer.Engine
import Submission.Close.Slices.Reader

/-! Fixed input format for a shifted color table. Given N sites, cell
zero holds N, followed by eight columns of N words. There is no rank,
depth, layer, request list, orbit or tensor evaluation on the input. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Color

abbrev Site (l : ℕ) (P A E : Type) := High l P A × Ax l E

def volume (l d : ℕ) (P A E : Type) [Fintype P] [Fintype A] [Fintype E] :=
  Fintype.card (Site l P A E) ^ d

structure Sample (l k u : ℕ) (P A E U W : Type)
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype P] [Fintype A] [Fintype E] where
  m : ℕ
  L : PackedGrid (m*k) l P A E U W
  left : ∀ z, (L.a z).natAbs ≤ (volume l (m*k) P A E+2)^u
  right : ∀ z, (L.b z).natAbs ≤ (volume l (m*k) P A E+2)^u

namespace Sample
variable {P A E U W : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
    [Fintype P] [Fintype A] [Fintype E] [Fintype U] [Fintype W]
    {l k u : ℕ}
    (x : Sample l k u P A E U W)

def size := volume l (x.m*k) P A E
def space (R : ℕ) := Layout.memory R (Layout.bank l P A E U W) k x.m
def steps (J R : ℕ) := Layout.operations l J k R x.m

def pack {d : ℕ} {V : Type} [Fintype V] (a : Ax d V) := (numbering V d a).val

def position {d : ℕ} : PackedPos d l P A E ≃ Fin (volume l d P A E) where
  toFun z := numbering (Site l P A E) _ (fun i => (z.1 i,z.2 i))
  invFun v := (fun i => ((numbering (Site l P A E) _).symm v i).1,
               fun i => ((numbering (Site l P A E) _).symm v i).2)
  left_inv z := by simp only [Equiv.symm_apply_apply]
  right_inv v := (numbering (Site l P A E) _).apply_symm_apply v

abbrev Point (x : Sample l k u P A E U W) := PackedPos (x.m*k) l P A E

def value (z : x.Point) (i : Fin 8) : ℤ :=
  match i.val with
  | 0 => x.L.a z
  | 1 => x.L.b z
  | 2 => pack (x.L.leftU z)
  | 3 => pack (x.L.rightU z)
  | 4 => pack (x.L.targetU z)
  | 5 => pack (x.L.leftW z)
  | 6 => pack (x.L.rightW z)
  | _ => pack (x.L.targetW z)

def word (i : Fin (8*x.size)) : ℤ :=
  let p := (finProdFinEquiv (m := 8) (n := x.size)).symm i
  x.value (position.symm p.2) p.1

def words := List.ofFn x.word

theorem length : x.words.length = 8*x.size+0 := List.length_ofFn

def addr (z : x.Point) (i : Fin 8) := (position z).val + x.size*i.val + 1

theorem addr_lt (z : x.Point) (i : Fin 8) : x.addr z i < 1+x.words.length := by
  have h : (position z).val + x.size*i.val < 8*x.size := (finProdFinEquiv (i,position z)).isLt
  rw [length,addr]
  omega

theorem read (z : x.Point) (i : Fin 8) :
    Port.tape x.size x.words (x.addr z i) = x.value z i := by
  let j : Fin (8*x.size) := finProdFinEquiv (i,position z)
  change Port.tape x.size (List.ofFn x.word) (j.val+1) = _
  rw [Port.tape,List.getD_cons_succ,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dif_pos j.isLt]
  change x.word j = _
  simp only [word,j,Equiv.symm_apply_apply]

theorem power : x.size = (Fintype.card (Site l P A E)^k)^x.m := by
  rw [size,volume,← Nat.pow_mul,Nat.mul_comm]

end Sample
end Close.Color
