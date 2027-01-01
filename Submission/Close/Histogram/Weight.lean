import Submission.Close.Histogram.Types

/-! A product measure on full bit strings. The exact cancellation
of unobserved coordinates is applied before estimating any exponent. -/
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

def mask (z : Site) : Finset Plane := match e with
  | col => z.points
  | row => z.pointsᶜ

theorem mask_size (z : Site) : (e.mask z).card = e.size z.kind := by
  cases e
  · exact z.card
  · rw [mask,card_compl,z.card,Fintype.card_congr slot,Fintype.card_fin]
    rfl

def restrict (x : Bits I Plane) : Bits I Plane :=
  fun j => select (e.mask (L t j.1)) (fun p => x (j.1,p)) j.2

def value (z : Site) (x : Plane → Bool) :=
  e.ratio z.kind (ones (select (e.mask z) x))

theorem value_pos (z : Site) (x : Plane → Bool) : 0 < e.value z x :=
  e.positive _ _ ((ones_le _ _).trans (e.mask_size z).le)

theorem value_sum (z : Site) :
    ∑ x, e.value z x = (Fintype.card (Plane → Bool) : ℝ) := by
  refine masked_sum (e.mask z) (e.ratio z.kind) ?_
  rw [e.mask_size]
  exact e.normalized _

def joint (x : Bits I Plane) := ∏ i, e.value (L t i) (fun p => x (i,p))

theorem joint_pos (x : Bits I Plane) : 0 < e.joint L t x :=
  prod_pos fun _ _ => e.value_pos _ _

theorem joint_sum :
    ∑ x, e.joint L t x = (Fintype.card (Bits I Plane) : ℝ) := by
  let u := Equiv.curry I Plane Bool
  let F := fun i => e.value (L t i)
  calc
    _ = ∑ x : I → Plane → Bool, ∏ i, F i (x i) :=
      u.sum_comp (fun x => ∏ i, F i (x i))
    _ = ∏ i, ∑ x, e.value (L t i) x :=
      (Fintype.prod_sum (κ := fun _ : I => Plane → Bool) F).symm
    _ = _ := by
      rw [Fintype.card_congr u,Fintype.card_fun]
      simp only [e.value_sum,prod_const,card_univ,Nat.cast_pow]

theorem joint_bits {n : ℕ} (hs : schedule L n) (x : Bits I Plane)
    (h : e.Matches L t (profile (e.restrict L t x))) :
    bits (e.joint L t x) = (n : ℝ) * e.law (fun p q => bits (p/q)) := by
  unfold joint
  rw [bits,Real.log_prod (fun _ _ => (e.value_pos _ _).ne'),Finset.sum_div]
  exact e.expectation L t hs h (fun p q => bits (p/q))

end Part
end Close.Histogram
