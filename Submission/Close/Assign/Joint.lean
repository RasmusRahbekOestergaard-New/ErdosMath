import Submission.Close.Assign.Incident

/-! One seed for the three simultaneous estimates. The final
coverage argument needs a positive density only, so no dependence
on a vanishing deficit appears in the number of spares. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Assign
open Finset Close.Physical Close.Physical.Nine Close.Histogram Close.Draw

variable {T I P Z A : Type} [Fintype I] [AddCommGroup P] [AddCommGroup Z] [AddCommGroup A]
variable [Fintype T] [AddCommGroup T] [Fintype P] [Fintype Z] [Fintype A]
    {G V : Type} [Fintype G] [AddCommGroup G] [Fintype V] [AddCommGroup V]
    (L : Plan T I) (μ : Motion G T I Plane) (φ : Z →+ V)
    (q : Seed T I P Z A)
open Estimate

structure Resources (P Z A : Type) [Fintype P] [Fintype Z] [Fintype A] (L : Plan T I) : Prop where
  ne : ∀ e : Part, ∀ t, (e.pool L t).Nonempty
  wide_row : ∀ t, Fintype.card (P × Z) ≤ Fintype.card T * (Part.row.pool L t).card
  wide_col : ∀ t, Fintype.card (P × A) ≤ (Part.col.pool L t).card
  thin : ∀ e : Part, ∀ t, ∀ x ∈ e.pool L t,
    ((e.pool L t).filter (fun u => Part.profile u = Part.profile x)).card *
      Fintype.card P ≤ (e.pool L t).card

def reach := Estimate.image (Part.row.pool L) (Part.col.pool L) (row q) (col q)
def chargeRows := rows (Part.row.pool L) (row q)
def chargeCols := columns (Part.col.pool L) (col q)
def price := chargeRows L q + chargeCols L q + loss L μ φ q

structure Good : Prop where
  dense : Fintype.card ((P × Z) × (P × A)) ≤ (reach L q).card * 512
  extra : Fintype.card V * incidents L μ φ q ≤
    8 * Fintype.card G * Fintype.card (Word T I Plane)

theorem good_of_le (w : Resources P Z A L) (h : price L μ φ q ≤ 8) :
    Good L μ φ q := by
  have a : 0 ≤ chargeRows L q := rows_nn _ _
  have b : 0 ≤ chargeCols L q := columns_nn _ _
  have c := loss_nn L μ φ q
  unfold price at h
  refine ⟨Estimate.size _ _ _ _ (w.ne .row) (w.ne .col) ?_ ?_,
    incident_bound L μ φ q (by linarith only [h,a,b])⟩
  · change chargeCols L q ≤ 8
    linarith only [h,a,c]
  · change chargeRows L q ≤ 8
    linarith only [h,b,c]

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) P] (hp : 10 ≤ p)
    (w : Resources P Z A L)
include hp w

theorem mean_rows : avg univ (fun q : Seed T I P Z A => chargeRows L q) ≤ 4 := by
  refine global_mean (Part.row.pool L) row (w.ne .row) ?_ (fun _ _ h x y => other h x y)
  intro t
  exact local_mean Part.profile (fun q : Seed T I P Z A => row q t)
    (fun _ _ h => along t h) (fun _ _ h => row_full hp t h) (w.ne .row t)
    (w.wide_row t) (by intro x hx; refine le_trans ?_ (w.thin .row t x hx); apply Nat.mul_le_mul_right; apply card_le_card; intro y hy; simpa using hy)

theorem mean_cols : avg univ (fun q : Seed T I P Z A => chargeCols L q) ≤ 3 := by
  apply column_mean (Part.col.pool L) col
  intro t
  have a := local_mean Part.profile (fun q : Seed T I P Z A => col q t)
    (fun _ _ h => column t h) (fun _ _ h => col_full hp t h)
    (w.ne .col t) (m := 1) (by rw [one_mul]; exact w.wide_col t) (by intro x hx; refine le_trans ?_ (w.thin .col t x hx); apply Nat.mul_le_mul_right; apply card_le_card; intro y hy; simpa using hy)
  norm_num at a
  exact a

theorem choose (sur : Function.Surjective φ) : ∃ q : Seed T I P Z A, Good L μ φ q := by
  have a := mean_rows L hp w
  have b := mean_cols L hp w
  have c := loss_mean (P := P) (A := A) L μ φ sur
  have h : avg univ (fun q : Seed T I P Z A => price L μ φ q) ≤ 8 := by
    unfold price
    rw [add,add]
    linarith only [a,b,c]
  obtain ⟨v,_,hv⟩ := sample univ_nonempty h
  exact ⟨v,good_of_le L μ φ v w hv⟩

end Close.Assign
