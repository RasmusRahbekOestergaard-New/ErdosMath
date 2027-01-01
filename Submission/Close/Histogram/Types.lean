import Submission.Close.Histogram.Laws

/-! Reorder the sites by mask and then by population. A histogram
test fixes every log-sum, including categories with zero frequency. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Histogram
open Close.Physical Close.Physical.Nine Close.Space Finset
open Face.LogBounds Shape
namespace Part

variable {T I : Type} [Fintype I] (e : Part) (L : Nine.Plan T I) (t : T)

abbrev Profile (I : Type) := I → Fin 10

def howMany (y : Profile I) (s : Shape) (k : Fin 10) :=
  ((bins L t s).filter (fun i => y i = k)).card

def Matches (y : Profile I) : Prop :=
  ∀ s k, e.denominator s * howMany L t y s k = (bins L t s).card * e.numerator s k.val

def profile (x : Bits I Plane) : Profile I := fun i => ⟨population x i,population_le x i⟩

theorem profile_count (x : Bits I Plane) (s : Shape) (k : Fin 10) :
    howMany L t (profile x) s k = Nine.count L t s x k.val := by
  simp only [howMany,Nine.count,profile,Fin.ext_iff]

theorem prescribed_iff (x : Bits I Plane) :
    prescribed L t x ↔ col.Matches L t (profile x) := by
  simp only [prescribed,Matches,profile_count,denominator,numerator]

theorem fair_iff (x : Bits I Plane) :
    fair L t x ↔ row.Matches L t (profile x) := by
  simp only [fair,Matches,profile_count,denominator,numerator]

theorem cell {y : Profile I} (h : e.Matches L t y) (s : Shape) (k : Fin 10) :
    (howMany L t y s k : ℝ) = ((bins L t s).card : ℝ) * e.r s k.val := by
  have g : (e.denominator s : ℝ) * (howMany L t y s k : ℝ) =
      ((bins L t s).card : ℝ) * (e.numerator s k.val : ℝ) := by exact_mod_cast h s k
  have hd : 0 < (e.denominator s : ℝ) := Nat.cast_pos.mpr (e.denom_pos s)
  rw [r,← mul_div_assoc,eq_div_iff hd.ne',mul_comm]
  exact g

theorem in_range {y : Profile I} (h : e.Matches L t y) (i : I) :
    (y i).val ≤ e.size (L t i).kind := by
  let s := (L t i).kind
  have ha : 0 < howMany L t y s (y i) := card_pos.mpr
    ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩⟩
  apply (e.support _ _).mp
  have hb := Nat.mul_pos (e.denom_pos s) ha
  rw [h s (y i)] at hb
  by_contra hn
  rw [Nat.eq_zero_of_not_pos hn,mul_zero] at hb
  exact (lt_irrefl _ hb)

theorem by_class {y : Profile I} (h : e.Matches L t y)
    (f : Shape → ℕ → ℝ) (s : Shape) :
    ∑ i ∈ bins L t s, f (L t i).kind (y i).val =
      ((bins L t s).card : ℝ) * ∑ k : Fin 10, e.r s k.val * f s k.val := by
  calc
    _ = ∑ i ∈ bins L t s, f s (y i).val :=
      sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = ∑ k : Fin 10, (howMany L t y s k : ℝ) * f s k.val := by
      rw [← sum_fiberwise' (bins L t s) y (fun k => f s k.val)]
      simp only [sum_const,nsmul_eq_mul,howMany]
    _ = _ := by simp_rw [e.cell L t h,mul_assoc]; rw [mul_sum]

theorem expectation {y : Profile I} {n : ℕ} (hs : schedule L n) (h : e.Matches L t y)
    (f : ℝ → ℝ → ℝ) :
    ∑ i, f (e.r (L t i).kind (y i).val) (e.q (L t i).kind (y i).val) =
      (n : ℝ) * e.law f := by
  let g := fun s k => f (e.r s k) (e.q s k)
  calc
    _ = ∑ s, ∑ i ∈ bins L t s, g (L t i).kind (y i).val :=
      (sum_fiberwise univ (fun i => (L t i).kind) (fun i => g (L t i).kind (y i).val)).symm
    _ = _ := by
      rw [law,mul_sum]
      refine sum_congr rfl fun s _ => ?_
      have b : (10:ℝ)^12 * ((bins L t s).card : ℝ) = (sites s : ℝ)*n := by
        exact_mod_cast hs t s
      rw [e.by_class L t h g s,← mul_assoc]
      exact congrArg (· * (∑ k : Fin 10, e.r s k.val * g s k.val))
        (show ((bins L t s).card : ℝ) = (n : ℝ)*((sites s : ℝ)/10^12) by linarith only [b])

end Part
end Close.Histogram
