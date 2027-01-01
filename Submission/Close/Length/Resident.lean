import Submission.Close.Length.Engine

/-! Use the high-water bound on the physical program inside the
calling context. We absorb the quadratic depth polynomial into two
field digits per packed letter, using a constant independent of m. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Outer
open Word3 Word3.Ram BOne.Arrays Close.Choose
open Close.Color Close.Outer.Tables Word3.Rank Finset
namespace Length
open Close.Physical Close.Join Close.Join.Sheet
open Close.Tensor.Transform

variable {p q d τ k r : ℕ} [Fact p.Prime]

variable {a l J g y c u v z : ℕ}

open Close.Space

theorem room_cap (ha : 0 < a) (hl : 0 < l) (f d : ℕ) :
    Launch.envelope f 2 (2^d) (cap p a l ^ d) ≤ (8*f) * room p (a*l) d := by
  have hp := (Fact.out : p.Prime).one_lt
  have w : 4 * cap p a l ≤ p^space (a*l) := by
    have t : 4 ≤ p^2 := Nat.pow_le_pow_left hp 2
    refine le_trans (Nat.mul_le_mul_right _ t) ?_
    rw [cap,radix,Space.limit,← pow_add,← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    have h := Nat.mul_pos ha hl
    rw [add_mul (1000000000000000000*a), mul_assoc 1000000000000000000, mul_assoc 623174696277073103]
    unfold Length.space
    omega
  have pos : 1 ≤ cap p a l ^ d := by
    unfold cap radix Space.limit
    have := (Fact.out : p.Prime).pos
    exact pow_pos (pow_pos (Nat.mul_pos (pow_pos this _) (pow_pos this _)) _) _
  have s : d+2 ≤ 2*2^d := by
    have : d < 2^d := Nat.lt_two_pow_self
    omega
  rw [Launch.envelope,Nat.log2_eq_log_two,Nat.log_pow (by decide : 1 < 2)]
  calc
    _ ≤ f*(2*cap p a l ^ d)*(2*2^d)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left s _)
    _ = (8*f)*(4*cap p a l)^d := by
      rw [mul_pow 4,show (4:ℕ) = 2^2 by decide,← pow_mul,mul_comm 2 d,pow_mul]
      ring
    _ ≤ (8*f)*(p^space (a*l))^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _)
    _ = _ := by rw [room,← pow_mul,mul_comm d]


variable {T G : Type} [AddCommGroup T] [AddCommGroup G] [Fintype T] [Fintype G]
    (μ : Motion G T (Space.Boxes (Space.multiplicity p a)) Plane)
    (b : Space.Design T p a) (gen : ℕ → AddSubgroup G)

def width (l : ℕ) :=
  slope (anchor p a) (inner p a) (Space.low p a) (front p a) (tail p a) ((b.plane μ).Side μ) l

def allocation (l R F Z : ℕ) := 8 * (scale (width μ b l) R 0 + searchScale (fDim a l) (tDim a l) F Z)

theorem resident (ha : 0 < a) (hl : 0 < l) (big : 1000000 ≤ p.log2)
    (layers : Layers p a J) (alphabet : Design.Alphabet p a l) (m k R F Z : ℕ) :
    Dispatch.space (b.book μ gen l J) (tail p a) p (fDim a l) (tDim a l) k R F Z m ≤
      allocation μ b l R F Z * room p (a*l) (m*k) := by
  let s := width μ b l
  have hp := (Fact.out : p.Prime).one_lt
  have x := Space.storage (anchor p a) (inner p a) (Space.low p a) (front p a) (tail p a)
    ((b.plane μ).Side μ) (high_dim hp) (colors_dim hp) (b.side μ hp big) l k m R
  rw [show peak (anchor p a) (inner p a) (Space.low p a) l (Space.limit p a) (m*k) =
      cap p a l ^ (m*k) by rw [cap,peak,sites_dim,← pow_mul]] at x
  have dep : m*k ≤ (2^(m*k) : ℕ).log2 := by rw [Nat.log2_eq_log_two,Nat.log_pow (by decide)]
  have f := envelope s R 0 dep (Nat.pow_le_pow_left (two_cap alphabet) (m*k))
  have z := search_memory (fDim a l) (tDim a l) F Z dep
    (Nat.pow_le_pow_left (widths layers l).1 _) (Nat.pow_le_pow_left (widths layers l).2 _)
  have w := room_cap (p := p) ha hl (scale s R 0 + searchScale (fDim a l) (tDim a l) F Z) (m*k)
  rw [Launch.envelope,add_mul,add_mul] at w
  have h := (Nat.add_le_add f z).trans w
  unfold Dispatch.space
  apply le_trans _ h
  rw [add_assoc]
  refine Nat.add_le_add ?_ le_rfl
  exact x.trans (Nat.le_add_left ..)

end Length
end Close.Outer
