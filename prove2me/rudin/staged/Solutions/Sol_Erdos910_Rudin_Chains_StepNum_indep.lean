import Mathlib
import Definitions.Def_Rudin_Continuum_Product
import Theorems.Thm_Erdos910_Rudin_Chains_StepNum_decode
import Theorems.Thm_Erdos910_Rudin_Chains_StepNum_run1
import Theorems.Thm_Erdos910_Rudin_Chains_StepNum_run2

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

theorem InRun.good_left {L m : ℕ} {x x' : ℝ} (h : InRun L m x x') : Good L m x :=
  h.imp And.left And.left

theorem InRun.good_right {L m : ℕ} {x x' : ℝ} (h : InRun L m x x') : Good L m x' :=
  h.imp And.right And.right

section Step

variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

theorem StepNum.encode1 {x q : ℝ} (hx : x * N - u ≤ k) :
    stepMap N u k (x * N - u, q) = (x, (1 + q) / N) := by
  have hN0 := hn.N_pos
  rw [stepMap_of_le hx, Prod.mk.injEq]
  exact ⟨by rw [div_eq_iff hN0.ne']; ring, rfl⟩

theorem StepNum.encode2 {x q : ℝ} (hx : (k : ℝ) + 1 ≤ u + 2 * k + 1 - x * N) :
    stepMap N u k (u + 2 * k + 1 - x * N, q) = (x, (5 - q) / N) := by
  have hN0 := hn.N_pos
  rw [stepMap_of_ge hx, Prod.mk.injEq]
  exact ⟨by rw [div_eq_iff hN0.ne']; ring, rfl⟩

end Step

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

end Chains

namespace Chains

variable {E : Type} [MetricSpace E]

end Chains

namespace RudinSeq

variable {E : Type} [MetricSpace E] (Q : RudinSeq E)

end RudinSeq

namespace Plane

open Chains
open RudinSeq (Section)

section heights

variable (U : Section Q)

end heights

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn
theorem solution {A : Set (ℝ × ℝ)} (hA : A ⊆ rect L')
    (hind : ∀ x x' y, InRun L' m' x x' → (x, y) ∈ A → (x', y) ∈ A) {x x' y : ℝ}
    (hxx : InRun L m x x') (h : (x, y) ∈ stepMap N u k '' A) : (x', y) ∈ stepMap N u k '' A := by
  have hN0 := hn.N_pos
  obtain ⟨p, hpA, hMp⟩ := h
  rcases hn.decode hxx.good_left (hA hpA) hMp with ⟨hxm, rfl, -⟩ | ⟨rfl, -⟩
  · have hr : x ∈ Icc ((m : ℝ) + 1) ((L : ℝ) - 1) ∧ x' ∈ Icc ((m : ℝ) + 1) ((L : ℝ) - 1) := by
      rcases hxx with ⟨⟨-, h⟩, -⟩ | h
      · exfalso; linarith
      · exact h
    refine ⟨(x' * N - u, N * y - 1), hind _ _ _ (Or.inl ⟨hn.run1 hr.1, hn.run1 hr.2⟩) hpA, ?_⟩
    have := (hn.run1 hr.2).2
    rw [hn.hm'] at this
    rw [hn.encode1 this]
    congr 1
    field_simp
    ring
  · refine ⟨(u + 2 * k + 1 - x' * N, 5 - N * y),
      hind _ _ _ (Or.inr ⟨hn.run2 hxx.good_left, hn.run2 hxx.good_right⟩) hpA, ?_⟩
    have := (hn.run2 hxx.good_right).1
    rw [hn.hm'] at this
    rw [hn.encode2 this]
    congr 1
    field_simp
    ring
