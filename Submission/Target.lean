import Submission.Cost
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
open scoped Classical
namespace Close.Shape.Shared
open Close.Space Close.Construction OAI.LinearAlgebra.SpectralBooks
variable {p q a l : ℕ} [Fact p.Prime]
theorem binary (p q d : ℕ) : cost p q d ≤ 2^(d*(Nat.clog 2 p*q)) := by
  unfold cost; conv_rhs => rw [mul_comm d, mul_assoc,mul_comm q d,pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) p) _

variable {P V I F J O K : Type} [Add V] [Fintype V] [Fintype I] [Fintype F]
  [Fintype J] [Fintype O] [Fintype K]
theorem rounding (long : Orbit.Long p) (hq : 0 < q) :
    (2:ℝ)^(z*(Nat.clog 2 p*q)) < (cost p q coreDigits : ℝ) := by
  let n := Nat.clog 2 p*q
  have rnd : 2^(z*n) ≤ cost p q (200+z) := by
    unfold n
    rw [mul_comm z,mul_assoc,mul_comm q z]
    exact Orbit.round long (by decide)
  have strict : cost p q (200+z) < cost p q coreDigits :=
    Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt
      (Nat.mul_lt_mul_of_pos_right (by decide : 200+z < coreDigits) hq)
  have v : ((2^(z*n) : ℕ) : ℝ) < (cost p q coreDigits : ℝ) := Nat.cast_lt.mpr (rnd.trans_lt strict)
  rw [Nat.cast_pow,Nat.cast_ofNat] at v; exact v

private theorem boundFit (h : Tariff) (n : ℕ) (hn : 0 < n)
    (M : Close.Tensor.Block P I O J K V) (u : Close.Tensor.Transform V F)
    (fit : Face.Padded.FitsBlock (size I F J O K)
      (362954062001000000*n) (624013709744000000*n) 0
      (260219104063000000*n) (1315943939979000000*n) (623173166063000000*n)) :
    asymptoticRank (M.shared u) ≤ (2:ℝ)^(z*n) := by
  refine BOne.Cap.comparison (realizes M u) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) ?_
  intro f hf
  refine spectral h hn ?_ f hf
  unfold resourcesAt
  exact Face.Padded.restrict_general (four M u) fit

theorem main_bound (h : Tariff) (long : Orbit.Long p) (hq : 0 < q)
    (M : Close.Tensor.Block P I O J K V) (u : Close.Tensor.Transform V F)
    (s : Sizes p q I J K F O) :
    asymptoticRank (M.shared u) < (cost p q coreDigits : ℝ) := by
  let n := Nat.clog 2 p*q
  have hn : 0 < n := by
    apply Nat.mul_pos _ hq
    by_contra! e
    have h1 := Nat.le_pow_clog (by decide : 1 < 2) p
    rw [Nat.eq_zero_of_le_zero e,pow_zero] at h1
    exact (Fact.out : p.Prime).one_lt.not_ge h1
  have fit : Face.Padded.FitsBlock (size I F J O K)
      (362954062001000000*n) (624013709744000000*n) 0
      (260219104063000000*n) (1315943939979000000*n) (623173166063000000*n) :=
    ⟨s.header.trans (binary p q 362954062001000000),s.frequency.trans (binary p q 624013709744000000),le_rfl,
      s.left.trans (binary p q 260219104063000000),s.output.trans (binary p q 1315943939979000000),s.right.trans (binary p q 623173166063000000)⟩
  exact (boundFit h n hn M u fit).trans_lt (rounding long hq)

theorem actual (h : Tariff) (B : Block p a) (hl : height ≤ l) :
    asymptoticRank (main B l) < (coreLimit p a l : ℝ) := by
  rw [core_eq]
  exact main_bound h B.field (Nat.mul_pos B.positive (height_pos.trans_le hl))
    ((layout B).localBlock l height (l*boundary+l+height) (Design.span_pos p a l))
    (mainEval p a l) (dimensions B hl)
end Close.Shape.Shared

namespace Race
open Close
theorem bound_of_tariff (h : Shape.Shared.Tariff) :
    EndStatement.ThreeSum.SolvedInTime ((1814636116 : Rat) / 1000000000) := by
  apply bound_of_main
  intro κ
  obtain ⟨I,_,_,_⟩ := install κ 0 0 (le_refl Space.height)
  let : Fact I.p.Prime := I.prime
  exact ⟨I,Shape.Shared.actual h I.block I.large⟩
end Race
