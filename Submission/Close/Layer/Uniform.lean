import Submission.Close.Tensor.Matrix
import Submission.Close.Layer.Binomial
import Submission.Close.Layer.Order

/-! One alphabet for all depths. Failed mode membership sends a row to
a harmless valid mode. If this happens the coefficient of the entire
layer is zero. This removes data-dependent output types from the RAM. -/
noncomputable section
open scoped Classical
namespace Close.Balance
open Face.Kernel Word3.Ram

variable {d l J : ℕ}

def fallback (hj : 0 < J) (g l : ℕ) : Mode l J (g+l+J) :=
  ⟨fun _ => ⟨J-1,by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    have e : J-(J-1) = 1 := by omega
    simp only [deficit,e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one]
    omega⟩⟩

def screen (hj : 0 < J) (g : ℕ) (v : Fin l → Fin J) : Mode l J (g+l+J) :=
  if h : v ∈ modes l J (g+l+J) then ⟨v,h⟩ else fallback hj g l

def schedule (hj : 0 < J) (g : ℕ) (f : Cells d l → Fin J) (i : Fin d) :=
  screen hj g (fun k => f (perm f (i,k)))

theorem schedule_active (hj : 0 < J) (g : ℕ) (f : Cells d l → Fin J)
    (nz : B (g*d) f ≠ 0) (i : Fin d) :
    (schedule hj g f i).val = (fun k => f (perm f (i,k))) := by
  have h := admissible f nz i
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  rw [cap,Nat.mul_div_cancel _ hd] at h
  simp only [schedule,screen,dif_pos h]

variable {X : Type} {C : Context X} {n : X → ℕ} {f : (x : X) → Cells (n x) l → Fin J}

theorem schedule_read (hj : 0 < J) (g : ℕ) (w : Width C n) (h : Read C n f) :
    Series C (N := n) (fun x => schedule hj g (f x)) :=
  (rearrange w h (a := fun x i j => f x (i,j)) h).map (screen hj g)

theorem layer_read (g : ℕ) (w : Width C n) (h : Read C n f) :
    Fast C (fun x => B (g*n x) (f x)) := by
  have deg : NatFast C (fun x => baseDegree (f x)) :=
    cell_sum w (fun x (u : Cells (n x) l) => J-(f x u).val-1)
      (fun ⦃_ _ _⦄ e _ p => (h.pull e).at_cell p (fun a => J-a.val-1))
  have m : Width C (fun x => Signs.nonzero (f x)) := by
    refine ⟨cell_sum w (fun x (u : Cells (n x) l) => Signs.indicator (f x u))
      (fun ⦃_ _ _⦄ e _ p => (h.pull e).at_cell p Signs.indicator), ?_⟩
    refine (w.right l).short.of_le ?_
    intro x
    calc
      _ ≤ ∑ _ : Cells (n x) l, (1:ℕ) := by
        apply Finset.sum_le_sum
        intro u _
        unfold Signs.indicator
        split <;> omega
      _ = _ := by simp [Cells]
  exact (Signs.signed_read m deg (w.left g)).change
    (fun x => (Signs.layer _ (f x)).symm)

end Close.Balance
