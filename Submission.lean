/- Adapted from @luce442's 3sum-1815405-lean at
987ed7abddd8d01bc0e2fe80edc537b3b5a8c904. See CREDITS for earlier authors.
This candidate retunes the rectangular dimensions, path and cutoff with
OpenAI Codex assistance. The upstream proof architecture is retained. -/
import Submission.Target
import Submission.Tight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Close.Shape.Shared
open Face Face.Padded
theorem paid : Tariff := by
  intro X _ _ cat A v hv t ht
  let u := Padded.rotate v
  have hu := Padded.rotate_ok A v hv
  have H := Padded.chords cat
  obtain ⟨ha,hab,hbc,hac⟩ := sorted
  have hP (o : X) : t / 1000000000010000000 ≤ wires (sites u) o := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 1000000000010000000)).mpr
    refine (ht o).trans ?_
    change bill v o ≤ wires (⟨v 0,v 2,v 1⟩ : Sites X) o * _
    norm_num [bill,wires,width,header,freq,outWidth]
    linarith only [dist_nonneg (x := o) (y := v 0),dist_nonneg (x := o) (y := v 1),
      dist_nonneg (x := o) (y := v 2),dist_nonneg (x := v 0) (y := v 1),
      dist_nonneg (x := v 0) (y := v 2)]
  have hl := tight_price (sites u) H (atlas_matrix A u hu)
    (center cat A u hu edgeC edgeB (ha.trans_le hab) hbc hac) hP
  norm_num [tight,z] at hl ⊢
  linarith only [hl]
end Close.Shape.Shared

theorem Race.bound :
    EndStatement.ThreeSum.SolvedInTime ((453659029 : Rat) / 250000000) := by
  rw [show (453659029 : Rat) / 250000000 = (1814636116 : Rat) / 1000000000 by decide +kernel]
  exact Race.bound_of_tariff Close.Shape.Shared.paid
#print axioms Race.bound
