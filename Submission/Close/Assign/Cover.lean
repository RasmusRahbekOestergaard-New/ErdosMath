import Submission.Close.Assign.Energy

/-! Good tags occupy at least half of the sampling mass. Their
row image covers a 1/32 fraction. Every row in that image carries
at least 1/16 of all column addresses. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Assign
open Finset Close.Physical Close.Physical.Nine Close.Histogram Close.Draw

namespace Estimate
variable {D V Y P Z T A : Type} [Fintype D] [Nonempty D] [Fintype Y] [Nonempty Y]
    [Fintype P] [Fintype Z] [Nonempty P] [Nonempty Z]
variable [Fintype T] [Nonempty T] [Fintype A] [Nonempty A]
    (s b : T → Finset V) (f : T → V → Y) (g : T → V → A)

def good (t : T) := localCost (b t) (g t) ≤ 16

theorem proportion (h : columns b g ≤ 8) :
    1/2 ≤ avg univ (fun t => ind (good b g t)) := by
  have u : avg univ (fun _ : T => 16) ≤
      avg univ (fun t => localCost (b t) (g t) + 16 * ind (good b g t)) := by
    refine mono fun t _ => ?_
    by_cases e : good b g t
    · rw [ind,if_pos e,mul_one]
      exact le_add_of_nonneg_left (cross_nn _ _ _ _)
    · rw [ind,if_neg e,mul_zero,add_zero]
      exact (lt_of_not_ge e).le
  rw [const univ_nonempty,add,left] at u
  unfold columns at h
  linarith only [h,u]

def support := univ.filter (fun y => ∃ t, good b g t ∧ ∃ x ∈ s t, f t x = y)

theorem mass_support (ne : ∀ t, (s t).Nonempty) (h : columns b g ≤ 8) :
    1/2 ≤ ∑ y ∈ support s b f g, mix s f y := by
  unfold mix
  rw [← exchange]
  apply (proportion b g h).trans
  refine mono fun t _ => ?_
  by_cases u : good b g t
  · rw [ind,if_pos u]
    exact (inside (ne t) (fun x hx => mem_filter.mpr
      ⟨mem_univ _,⟨t,u,x,hx,rfl⟩⟩)).ge
  · rw [ind,if_neg u]
    exact sum_nonneg fun _ _ => dist_nn _ _ _

theorem row_size (ne : ∀ t, (s t).Nonempty) (h : columns b g ≤ 8)
    (k : rows s f ≤ 8) : Fintype.card Y ≤ (support s b f g).card * 32 := by
  have u := mass_support s b f g ne h
  have v := cauchy (mix s f) (support s b f g)
  rw [← distribution_rows] at v
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) u 2)
    (num_pos Y).le
  have r := (a.trans v).trans (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg _))
  have d : num Y ≤ ((support s b f g).card : ℝ)*32 := by linarith only [r]
  unfold num at d
  exact_mod_cast d

def image := univ.filter fun z : Y × A =>
  ∃ t, (∃ x ∈ s t, f t x = z.1) ∧ (∃ x ∈ b t, g t x = z.2)

theorem width (ne : ∀ t, (b t).Nonempty) {y : Y} (h : y ∈ support s b f g) :
    Fintype.card A ≤ ((image s b f g).filter (fun z => z.1 = y)).card * 16 := by
  obtain ⟨t,u,x,hx,hf⟩ := (mem_filter.mp h).2
  have w := local_size (ne t) (g t) u
  refine w.trans (Nat.mul_le_mul_right _ (card_le_card_of_injOn (fun a => (y,a)) ?_ ?_))
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,⟨t,⟨x,hx,hf⟩,⟨v,hv,rfl⟩⟩⟩,rfl⟩
  · exact fun _ _ _ _ he => congrArg Prod.snd he

theorem size (ns : ∀ t, (s t).Nonempty) (nb : ∀ t, (b t).Nonempty)
    (h : columns b g ≤ 8) (k : rows s f ≤ 8) :
    Fintype.card (Y × A) ≤ (image s b f g).card * 512 := by
  let C := image s b f g
  let S := support s b f g
  let q := fun y => (C.filter (fun z => z.1 = y)).card
  have w : (∑ _y ∈ S, Fintype.card A) ≤ ∑ y ∈ S, q y * 16 :=
    sum_le_sum fun _ hy => width s b f g nb hy
  have u : (∑ y ∈ S, q y) ≤ C.card := by
    apply (sum_le_sum_of_subset (subset_univ _)).trans_eq
    exact (card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => mem_univ _)).symm
  rw [sum_const,smul_eq_mul,← sum_mul] at w
  rw [Fintype.card_prod]
  calc
    _ ≤ (S.card*32)*Fintype.card A := Nat.mul_le_mul_right _ (row_size s b f g ns h k)
    _ = (S.card*Fintype.card A)*32 := by ring
    _ ≤ C.card*16*32 := Nat.mul_le_mul_right _ (w.trans (Nat.mul_le_mul_right _ u))
    _ = _ := by rw [mul_assoc] <;> rfl

end Estimate
end Close.Assign
