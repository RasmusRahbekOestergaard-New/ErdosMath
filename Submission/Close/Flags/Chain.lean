import Submission.Close.Output.Cosets
import Submission.BOne.GoodFlag

/-! Build a nested additive chain by first changing coordinates,
then setting the remaining suffix to zero. The same levels are used
by the output encoder, the polynomial and the weighted-cost proof. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Flags
open Close.Output BOne.Flag Finset

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {J : ℕ}
    (a : Change K V J)

def band (i : ℕ) : AddSubgroup (Grid V J) where
  carrier := {x | ∀ k, i ≤ k.val → a x k = 0}
  zero_mem' k _ := by simp
  add_mem' := by
    intro x y hx hy k h
    rw [map_add,Pi.add_apply,hx k h,hy k h,zero_add]
  neg_mem' := by
    intro x hx k h
    rw [map_neg,Pi.neg_apply,hx k h,neg_zero]

def steps (i : ℕ) := band a (i+1)

theorem in_band (x : Grid V J) (i : ℕ) : x ∈ band a i ↔ stop (a x) ≤ i :=
  (stop_iff _ _).symm

theorem chain_eq (i : ℕ) : Close.Color.chain (steps a) i = band a i := by
  induction i with
  | zero =>
    ext x
    rw [Close.Color.chain,AddSubgroup.mem_bot,in_band,Nat.le_zero,stop_zero,
      map_eq_zero_iff _ a.injective]
  | succ i ih =>
    rw [Close.Color.chain,ih]
    apply sup_eq_right.mpr
    intro x h
    exact (in_band a _ _).mpr (Nat.le_succ_of_le ((in_band a _ _).mp h))

theorem level (x : Grid V J) :
    Close.Color.level (steps a) J x = stop (a x) := by
  apply Nat.le_antisymm
  · exact Nat.find_min' (Close.Color.has_level (steps a) J x) (Or.inr (by
      rw [chain_eq,in_band]))
  · rcases (show Close.Color.level (steps a) J x = J ∨
        x ∈ Close.Color.chain (steps a) (Close.Color.level (steps a) J x) from
      Nat.find_spec (Close.Color.has_level (steps a) J x)) with h | h
    · rw [h]
      exact Nat.le_of_lt_succ (position (a x)).isLt
    · rwa [chain_eq,in_band] at h

def extend (i : Fin J) (z : Fin i.val → V) : ↥(band a i.val) :=
  ⟨a.symm (fun k => if h : k.val < i.val then z ⟨k.val,h⟩ else 0),by
    intro j hj
    rw [a.apply_symm_apply,dif_neg (not_lt.mpr hj)]⟩

theorem extend_inj (i : Fin J) : Function.Injective (extend a i) := by
  intro x y e
  have f := congrArg (fun v : ↥(band a i.val) => a v.val) e
  funext k
  have h := congrFun f ⟨k.val,k.isLt.trans i.isLt⟩
  simpa only [extend,a.apply_symm_apply,dif_pos k.isLt] using h

variable [Fintype V]

theorem count (i : Fin J) : Fintype.card V^i.val ≤ Fintype.card ↥(band a i.val) := by
  simpa only [Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective _ (extend_inj a i)

theorem enough : Growth (steps a) J (Fintype.card V) := by
  intro i
  rw [chain_eq]
  apply le_trans _ (Nat.mul_le_mul_left _ (count a i))
  rw [← pow_add,Nat.sub_add_cancel i.isLt.le]; simp only [Grid,Fintype.card_fun,Fintype.card_fin] <;> exact le_rfl

theorem weight (x : Grid V J) :
    Face.Kernel.credit J (Close.Color.level (steps a) J x) = BOne.Shell.mass ((depth a).rank x) := by
  rw [level]
  rfl

end Close.Flags
