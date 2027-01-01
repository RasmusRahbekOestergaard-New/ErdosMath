import Submission.Close.Output.Orbits

/-! The additive chain may be presented by any generating family.
Each occupied coset has room for all elements of its subgroup. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Output
open Close.Color Close.Balance Close.Physical Finset

variable {G : Type} [AddCommGroup G] [Fintype G] (gen : ℕ → AddSubgroup G)
    {J y : ℕ}

def parts (i : ℕ) := univ.image (coset gen i)
def member (i : ℕ) (x : G) : ↥(parts gen i) := ⟨coset gen i x,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩

theorem choose_rep (i : ℕ) (t : ↥(parts gen i)) : ∃ x, coset gen i x = t.val := by
  obtain ⟨x,_,e⟩ := mem_image.mp t.property
  exact ⟨x,e⟩

def occupy (i : ℕ) (t : ↥(parts gen i) × ↥(chain gen i)) : G :=
  (choose_rep gen i t.1).choose + t.2.val

theorem recover (i : ℕ) (t : ↥(parts gen i) × ↥(chain gen i)) :
    member gen i (occupy gen i t) = t.1 := by
  apply Subtype.ext
  change coset gen i (occupy gen i t) = _
  rw [← (choose_rep gen i t.1).choose_spec,eq_comm,same_coset,occupy,add_sub_cancel_left]
  exact t.2.property

theorem occupy_inj (i : ℕ) : Function.Injective (occupy gen i) := by
  rintro ⟨s,a⟩ ⟨t,b⟩ h
  have e : s = t := (recover gen i (s,a)).symm.trans
    ((congrArg (member gen i) h).trans (recover gen i (t,b)))
  subst t
  exact Prod.ext rfl (Subtype.ext (add_left_cancel h))

theorem size (i : ℕ) :
    (parts gen i).card * Fintype.card ↥(chain gen i) ≤ Fintype.card G := by
  simpa only [Fintype.card_prod,Fintype.card_coe] using
    Fintype.card_le_of_injective _ (occupy_inj gen i)

def Growth (J y : ℕ) :=
  ∀ i : Fin J, Fintype.card G ≤ y^(J-i.val) * Fintype.card ↥(chain gen i.val)

theorem width (step : Growth gen J y) (i : Fin J) : (parts gen i.val).card ≤ y^(J-i.val) := by
  have h : 0 < Fintype.card ↥(chain gen i.val) := Fintype.card_pos
  exact Nat.le_of_mul_le_mul_right ((size gen i.val).trans (step i)) h

theorem geometric (hG : Fintype.card G = y^J)
    (h : ∀ i : Fin J, Fintype.card ↥(chain gen i.val) = y^i.val) : Growth gen J y := by
  intro i
  rw [hG,h,← pow_add,Nat.sub_add_cancel i.isLt.le]

theorem pattern_bound {l c : ℕ} (step : Growth gen J y) (hy : 0 < y)
    (m : Mode l J c) : (∏ i, (parts gen (m.val i).val).card) ≤ y^c := by
  apply le_trans (prod_le_prod' (s := univ) (fun i _ => width gen step (m.val i)))
  rw [Finset.prod_pow_eq_pow_sum]
  exact Nat.pow_le_pow_right hy (mem_filter.mp m.property).2

end Close.Output
