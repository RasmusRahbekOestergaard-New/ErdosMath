import Submission.Close.Physical.Histogram

/-! The set of sites is a genuine finite type with the required
multiplicities. A tag may permute the sites independently and select
an affine image independently at each site. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Space
open Close.Physical Close.Physical.Nine Close.Color Close.Join Close.Join.Sheet
open Finset
open Shape

abbrev Boxes (c : ℕ) := Σ s : Shape, Fin (sites s * c)

structure Order (T : Type) (c : ℕ) where
  arrange : T → Equiv.Perm (Boxes c)
  affine : T → Boxes c → Nine.Affine

namespace Order
variable {T : Type} {c : ℕ} (L : Order T c)

def plan : Plan T (Boxes c) :=
  fun t i => ⟨(L.arrange t i).1,L.affine t i⟩

theorem sum_kinds (t : T) (f : Shape → ℕ) :
    ∑ i, f (L.plan t i).kind =
      (sites one * f one + sites three * f three + sites five * f five + sites six * f six) * c := by
  have full : (Finset.univ : Finset Shape) = {one,three,five,six} := by
    ext s
    cases s <;> simp
  calc
    _ = ∑ i : Boxes c, f i.1 := Equiv.sum_comp (L.arrange t) (fun i => f i.1)
    _ = ∑ s, (sites s*c)*f s := by
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    _ = _ := by rw [full]; simp; ring

theorem number (t : T) (s : Shape) : (bins L.plan t s).card = sites s * c := by
  rw [bins,Finset.card_filter]
  have h := L.sum_kinds t (fun a => if a = s then 1 else 0)
  cases s <;> simpa using h

theorem frequency : schedule L.plan (10^12*c) := by
  intro t s
  rw [L.number]
  ring

theorem source_slots (t : T) :
    ((Finset.univ : Finset (Boxes c × Plane)).filter
      (fun i => source L.plan t i = true)).card = 623174073103*c := by
  rw [Finset.card_filter,Fintype.sum_prod_type]
  have h (i : Boxes c) :
      (∑ j : Plane, if source L.plan t (i,j) = true then 1 else 0 : ℕ) =
        width (L.plan t i).kind := by
    rw [← Finset.card_filter]
    exact source_count _ _ _
  simp_rw [h]
  rw [L.sum_kinds t width]
  exact congrArg (· * c) (show sites one * width one + sites three * width three +
    sites five * width five + sites six * width six = 623174073103 by decide)

end Order

namespace Capacity

variable {P A E U T I Q : Type}
    [AddCommGroup P] [AddCommGroup A] [AddCommGroup E] [AddCommGroup U]
    [Fintype I] [Fintype Q] (B : Board P A E U T I Q)
variable {G : Type} [AddCommGroup G] [AddCommGroup T] [AddCommGroup Q]
    (μ : Motion G T I Q)
variable [Fintype G] [Fintype T] [Fintype P] [Fintype A] [Fintype E] [Fintype U]
variable (gen : ℕ → AddSubgroup G) {J : ℕ}

theorem hole {N : ℕ} (h : ∀ t, ((Finset.univ : Finset (I × Q)).filter
    (fun j => B.mask t j = true)).card ≤ N) (b : Board.Batch G T) :
    Fintype.card (B.Hole μ b) ≤ 2^N := by
  unfold Board.Hole
  unfold Cut.Missing
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_subtype]
  refine Nat.pow_le_pow_right (by decide) (le_trans ?_ (h b.2))
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩

theorem side {N : ℕ} (h : ∀ t, ((Finset.univ : Finset (I × Q)).filter
    (fun j => B.mask t j = true)).card ≤ N) (b : B.Mode G) :
    Fintype.card (B.Side μ b) ≤ 2^N := by
  cases b with
  | inl t => exact hole B μ h t
  | inr x =>
    change Fintype.card Unit ≤ _
    rw [Fintype.card_unit]
    exact Nat.one_le_pow _ _ (by decide)

end Capacity
end Close.Space
