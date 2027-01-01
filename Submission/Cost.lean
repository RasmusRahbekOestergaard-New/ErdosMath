import Submission.Shared
/- Uses the same spectral realization as Trial.Bridge and the charging lemmas
   from Word3.Format. Coordinates are in the order input, output, input. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace Close.Shape.Shared
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3
open Word3.Format
open scoped Classical NNReal

def z : ℕ := 1684996154999999700
def resourcesAt (n : ℕ) := Face.Padded.factors ℚ
  (362954062001000000*n) (624013709744000000*n) 0
  (260219104063000000*n) (1315943939979000000*n) (623173166063000000*n)

variable {X : Type} [MetricSpace X]
def bill (v : Fin 3 → X) (o : X) : ℝ :=
  362954062001000000 * ((dist (v 0) (v 1) + dist o (v 0) + dist o (v 1))/2) +
  624013709744000000 * ((dist (v 0) (v 2) + dist o (v 0) + dist o (v 2))/2) +
  260219104063000000 * dist o (v 0) + 1315943939979000000 * dist o (v 1) +
  623173166063000000 * dist o (v 2)

theorem charge (n : ℕ) (A : Prices.Atlas ℚ X) (v : Fin 3 → X) (o : X) :
    A.price (marks v o) (resourcesAt n) ≤ n * bill v o := by
  have h := (((((charge_three (Word3.prices ℚ) A v o 0 1 (362954062001000000*n)).mul
    (charge_three (Word3.prices ℚ) A v o 0 2 (624013709744000000*n))).mul
    (charge_three (Word3.prices ℚ) A v o 1 2 0)).mul
    (charge_two A v o 0 (260219104063000000*n))).mul
    (charge_two A v o 1 (1315943939979000000*n))).mul (charge_two A v o 2 (623173166063000000*n))
  refine h.2.trans_eq ?_
  unfold bill
  push_cast
  ring

/-- Remaining metric obligation, in 10^18 units. -/
def Tariff : Prop :=
  ∀ {Y : Type} [MetricSpace Y] [CompleteSpace Y], CATZero Y →
    ∀ (A : Prices.Atlas ℚ Y) (v : Fin 3 → Y), A.price v 2 ≤ 1 →
    ∀ t : ℝ, (∀ o, t ≤ bill v o) → t ≤ z

theorem spectral (h : Tariff) {n : ℕ} (hn : 0 < n) {T : Tensor ℚ (Fin 3)}
    (ht : Tensor.pad Unit T ≤ resourcesAt n) (f : Rectangle.Point ℚ) (hf : Monotone f) :
    (f T : ℝ) ≤ 2^(z*n) := by
  have hp : Tensor.values 1 (NNReal.toRealHom.comp f) ∈ Tensor.ordinary ℚ (Fin 3) 1 :=
    ⟨1,⟨zero_le_one,le_rfl⟩,_,Rectangle.mono_real hf,rfl⟩
  obtain ⟨Y,_,_,v,hC,A,hA⟩ := Routing.realize_atlas (Routing.spectralComparison ℚ) hp
  have h1 : A.price v 2 ≤ 1 := by
    rw [hA]
    have h2 : f 2 = 2 := by simpa using map_natCast f 2
    simp [Tensor.values,h2,(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  have pos : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hh : A.price v T / n ≤ z := by
    apply h (Geom.comparison_cat hC) A v h1
    intro o
    apply (div_le_iff₀ pos).mpr
    rw [mul_comm]
    change A.price (marks v o ∘ (Sum.inl : Fin 3 → Word3.Format.Sites)) T ≤ _
    rw [A.place,Function.comp_apply,Tensor.place_inl]
    exact (Diagonal.mono A _ ht).trans (charge n A v o)
  rw [hA,div_le_iff₀ pos,mul_comm] at hh
  have hb : Real.log (f T : ℝ) / Real.log 2 ≤ (n:ℝ)*z := by
    simpa only [Tensor.values,one_mul,RingHom.comp_apply,NNReal.coe_toRealHom] using hh
  rcases (NNReal.coe_nonneg (f T)).eq_or_lt with hz | hpos
  · rw [← hz]; positivity
  apply (Real.log_le_log_iff hpos (by positivity)).mp
  rw [Real.log_pow,Nat.cast_mul,mul_comm (z:ℝ)]
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp hb
end Close.Shape.Shared
