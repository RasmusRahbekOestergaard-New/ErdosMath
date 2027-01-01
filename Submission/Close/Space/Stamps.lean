import Submission.Close.Space.Arrays

/-! Width of the two selector tensors, including all local modes and
all displacement levels. Reserve 60 field digits per replication of a
physical item for the finite prefix index. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Space
open Close.Physical Close.Physical.Nine Close.Color Close.Join Close.Join.Sheet
open Close.Choose Close.Choose.Dispatch Close.Tensor.Transform
open Close.Score

def Layers (p a J : ℕ) := J+1 ≤ p^(100*a)

theorem layers_of_le {p a J : ℕ} (hp : 1 < p) (h : J ≤ 100*a) : Layers p a J :=
  (Nat.succ_le_of_lt (show J < 2^J from Nat.lt_two_pow_self)).trans
    ((Nat.pow_le_pow_left hp J).trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hp) h))

theorem stretch (c d : ℕ) : c*d+1 ≤ (c+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,mul_add c d 1,mul_one]
    apply le_trans _ (Nat.mul_le_mul_right (c+1) ih)
    rw [add_mul,mul_add,one_mul,mul_one]
    omega

theorem modes_le {p a c : ℕ} (hp : 1 < p) (hc : c+1 ≤ 2^60) (l : ℕ) :
    l*(c*a)+1 ≤ (p^(60*a))^l := by
  calc
    _ = c*(a*l)+1 := by ring
    _ ≤ (c+1)^(a*l) := stretch _ _
    _ ≤ (p^60)^(a*l) := Nat.pow_le_pow_left (hc.trans (Nat.pow_le_pow_left hp _)) _
    _ = _ := by rw [← pow_mul,← pow_mul,mul_assoc]

def fWidth (p a l J : ℕ) [Fact p.Prime] :=
  firstWidth p l J (fDim a l) (anchor p a) (inner p a) (low p a) (front p a)
def tWidth (p a l J : ℕ) [Fact p.Prime] :=
  lastWidth l J (tDim a l) (anchor p a) (inner p a) (low p a) (front p a) (tail p a)
def cap (p a l : ℕ) := (radix p a * limit p a)^l

variable {p a J : ℕ} [Fact p.Prime]

theorem fWidth_eq (l : ℕ) :
    fWidth p a l J = (J+1)^l * (fDim a l + 1) *
      (radix p a * p^(247186875806000000*a))^l := by
  simp only [fWidth,firstWidth,widthOf,Stamp,Pattern,Paint,Face.Rows.Table.Row,High,Ax,
    Coordinates.Blank,Word3.Rank.Dig,anchor,inner,low,front,Digits,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_zero,mul_one,radix,← pow_mul,← pow_add]
  ring

theorem tWidth_eq (l : ℕ) :
    tWidth p a l J = (J+1)^l * (tDim a l + 1) *
      (radix p a * p^(376826833937000000*a))^l := by
  simp only [tWidth,lastWidth,widthOf,Stamp,Pattern,Paint,Face.Rows.Table.Row,High,Ax,
    anchor,inner,low,front,tail,Digits,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    ZMod.card,radix,← pow_mul,← pow_add]
  ring

def stampRate (p a z : ℕ) := radix p a * p^((z+160)*a)

theorem width_le {c : ℕ} (layers : Layers p a J) (hc : c+1 ≤ 2^60) (z l : ℕ) :
    (J+1)^l * (l*(c*a)+1) * (radix p a * p^(z*a))^l ≤ (stampRate p a z)^l := by
  have hp := (Fact.out : p.Prime).one_lt
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left layers l)
    (modes_le hp hc l))) ?_
  rw [← mul_pow,← mul_pow]
  apply Nat.pow_le_pow_left
  rw [← pow_add,mul_left_comm,← pow_add,stampRate]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hp) (by apply le_of_eq; ring))

theorem rate_le (z : ℕ) (h : z+160 ≤ 623174696277073103) (a l : ℕ) :
    (stampRate p a z)^l ≤ cap p a l :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (Nat.mul_le_mul_right _ h))) _

theorem widths (layers : Layers p a J) (l : ℕ) :
    fWidth p a l J ≤ cap p a l ∧ tWidth p a l J ≤ cap p a l := by
  rw [fWidth_eq,tWidth_eq]
  exact ⟨(width_le (c := 247186875806000000) layers (by decide) 247186875806000000 l).trans
      (rate_le (p := p) 247186875806000000 (by decide) a l),
    (width_le (c := 129639958131000000) layers (by decide) 376826833937000000 l).trans
      (rate_le (p := p) 376826833937000000 (by decide) a l)⟩

end Close.Space
