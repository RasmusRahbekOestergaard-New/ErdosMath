import Submission.Close.Construction

/-! Integer format of the actual coefficient array. The shared
frequency uses all 2p−1 interpolation nodes. Header segmentation
uses an additional incomplete segment per header. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Shape
open Close.Color Close.Space Close.Construction Fintype
open Close.Tensor.Transform

variable {p a l : ℕ} [Fact p.Prime]

structure Sizes (p q : ℕ) (I J K F O : Type) [Fintype I] [Fintype J] [Fintype K]
    [Fintype F] [Fintype O] : Prop where
  header : card I ≤ cost p q 362954062001000000
  left : card J ≤ cost p q 260219104063000000
  right : card K ≤ cost p q 623173166063000000
  frequency : card F ≤ cost p q 624013709744000000
  output : card O ≤ cost p q 1315943939979000000

theorem nodes (h : Wide p) (a l : ℕ) :
    card (PairFreq p a l) ≤ cost p (a*l) 624013709744000000 := by
  have e : 2^(624013709743000000*a) ≤ p^(1000000*a) :=
    small_exp h (by decide : 2 ≤ 2^1) (by omega)
  rw [(Design.frequency p a l).1,← packed]
  apply le_trans (Nat.pow_le_pow_left (Nat.sub_le (2*p) 1) _)
  rw [pow_mul (2*p),mul_pow]
  apply Nat.pow_le_pow_left
  apply le_trans (Nat.mul_le_mul_right _ e)
  rw [cost,← pow_add]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)

theorem left (p a l : ℕ) [Fact p.Prime] :
    card (Ax l (inner p a)) = cost p (a*l) 260219104063000000 := by
  simp only [Ax,Space.inner,Digits,card_fun,card_fin,ZMod.card,cost,← pow_mul,mul_assoc]

theorem right (p a l : ℕ) [Fact p.Prime] :
    card (High l (anchor p a) (inner p a)) = cost p (a*l) 623173166063000000 := by
  unfold High; rw [card_prod,left]
  unfold Ax; rw [card_fun,card_fin,head_size,headWidth,product]
  <;> rfl

variable (B : Block p a)

abbrev layout := ((B.design.plane B.move).mark B.move B.chain).layout

abbrev segment (l : ℕ) :=
  ((layout B).groups l height (l*boundary+l+height)).Segment (spanWidth p a l)

theorem headers (hl : height ≤ l) :
    card (segment B l) ≤ cost p (a*l) 362954062001000000 := by
  have lpos := height_pos.trans_le hl
  have h := B.design.blocks B.move B.chain B.flag.1 Fintype.card_pos l (l*boundary)
    (Design.span_pos p a l)
  apply (h.trans (B.design.segment_bound B.move B.positive hl B.layers B.counts
    (chosen_sizes B.field.wide B.positive))).trans
  rw [two_mul]
  exact twice (Nat.mul_pos B.positive lpos) (by decide)

theorem dimensions (hl : height ≤ l) :
    Sizes p (a*l) (segment B l) (Ax l (inner p a))
      (High l (anchor p a) (inner p a)) (PairFreq p a l) (Fin (spanWidth p a l)) :=
  ⟨headers B hl,(left p a l).le,(right p a l).le,nodes B.field.wide a l,(card_fin _).le⟩

end Close.Shape
