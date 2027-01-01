import Submission.Close.Histogram.Weight

/-! Supply discount for every choice of motion, affine images,
row decoder and reconstruction table. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Space
open Close.Physical Close.Flags Close.Flags.Kind Close.Output
open BOne.Flag Finset
namespace Design
variable {T : Type} [AddCommGroup T] [Fintype T]
    {p a l s : ℕ} [Fact p.Prime]
    (μ : Motion (Shift p a) T (Boxes (multiplicity p a)) Plane) (d : Design T p a)
open Close.Histogram Close.Physical.Nine Face.LogBounds

theorem discount_bits (p a : ℕ) [Fact p.Prime] :
    bits (discount p a : ℝ) ≤ ((10^12 * multiplicity p a : ℕ) : ℝ) * Face.Final.sourceLoss := by
  have hp := (Fact.out : p.Prime).pos
  have h : discount p a ≤ 2^(Nat.clog 2 p * (907000000000*a)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) p) _
  have g : (discount p a : ℝ) ≤ (2:ℝ)^(Nat.clog 2 p * (907000000000*a)) := by
    exact_mod_cast h
  have u : 0 < (discount p a : ℝ) := Nat.cast_pos.mpr (pow_pos hp _)
  have t : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ ≤ bits ((2:ℝ)^(Nat.clog 2 p * (907000000000*a))) :=
      div_le_div_of_nonneg_right (Real.log_le_log u g) t.le
    _ = ((10^12 * multiplicity p a : ℕ) : ℝ) * Face.Final.saving := by
      rw [bits,Real.log_pow,mul_div_cancel_right₀ _ t.ne']
      norm_num [multiplicity,Face.Final.saving]
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left Face.Final.saving_valid.le (by positivity)

theorem approved_iff (t : T) (x : Bits (Boxes (multiplicity p a)) Plane) :
    (d.plane μ).newOK (t,x) = true ↔
      Part.col.Matches d.order.plan t (Part.profile (Part.col.restrict d.order.plan t x)) := by
  rw [← Part.prescribed_iff]
  have b : (d.plane μ).colBits (t,x) = Part.col.restrict d.order.plan t x := by
    funext j
    change (if source d.order.plan t j then x j else false) = _
    unfold Close.Histogram.Part.restrict Histogram.select; simp only [source,decide_eq_true_eq,Close.Histogram.Part.mask] <;> first | rfl | congr 1; exact Subsingleton.elim _ _
  change decide (prescribed d.order.plan t ((d.plane μ).colBits (t,x))) = true ↔ _
  rw [decide_eq_true_eq,b]

theorem sieve : Screen.Sieve (d.plane μ) (discount p a) := by
  intro t
  let L := d.order.plan
  let ok := fun x => (d.plane μ).newOK (t,x) = true
  have point (x : Bits (Boxes (multiplicity p a)) Plane) :
      (Score.flag (ok x) : ℝ) * (discount p a : ℝ) ≤ Part.col.joint L t x := by
    by_cases h : ok x
    · have he := Part.col.joint_bits L t d.order.frequency x ((d.approved_iff μ t x).mp h)
      rw [Part.source] at he
      have le := (discount_bits p a).trans he.ge
      have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      simp only [Score.flag,if_pos h,Nat.cast_one,one_mul]
      apply (Real.log_le_log_iff (Nat.cast_pos.mpr (pow_pos (Fact.out : p.Prime).pos _))
        (Part.col.joint_pos L t x)).mp
      exact (div_le_div_iff_of_pos_right hpos).mp le
    · simp only [Score.flag,if_neg h,Nat.cast_zero,zero_mul]
      exact (Part.col.joint_pos L t x).le
  have h := sum_le_sum (s := univ) (fun x _ => point x)
  rw [← sum_mul,← Nat.cast_sum,← Nat.cast_mul] at h
  apply Nat.cast_le (α := ℝ) |>.mp
  refine h.trans_eq ?_
  convert Part.col.joint_sum L t using 2 <;> first | rfl | exact Subsingleton.elim _ _ | ext; simp

theorem from_counts (hp : Wide p) (ha : 0 < a)
    (hh : Flags.sum (d.plane μ) μ Kind.holes ≤ cost p a 920000000000000000)
    (hv : Flags.sum (d.plane μ) μ Kind.views ≤ cost p a 1870360948910000000)
    (hc : Screen.count (d.plane μ) μ ≤ cost p a 1800000000000000000) :
    d.Counts μ boundary :=
  d.counts μ hp ha ⟨hh,hv,d.sieve μ,hc⟩

end Design
end Close.Space
