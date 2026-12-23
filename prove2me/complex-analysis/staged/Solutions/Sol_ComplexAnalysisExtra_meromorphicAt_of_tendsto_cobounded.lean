import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Meromorphic.Order
import Theorems.Thm_ComplexAnalysisExtra_casorati_weierstrass

open Complex Filter Topology Metric Set Function
open scoped ComplexConjugate
open ComplexAnalysisExtra

theorem solution {f : ℂ → ℂ} {c : ℂ}
    (hf : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z)
    (hlim : Tendsto f (𝓝[≠] c) (Bornology.cobounded ℂ)) :
    MeromorphicAt f c ∧ meromorphicOrderAt f c < 0 := by
  have hmero : MeromorphicAt f c := by
    by_contra hnm
    have hbig : ∀ᶠ z in 𝓝[≠] c, 1 < ‖f z‖ :=
      (tendsto_norm_cobounded_atTop.comp hlim).eventually (eventually_gt_atTop 1)
    obtain ⟨U, hUo, hcU, hUc⟩ := mem_nhdsWithin.1 hbig
    have hd := casorati_weierstrass hf hnm U (hUo.mem_nhds hcU)
    obtain ⟨_, hz1, z, hz, rfl⟩ := hd.inter_open_nonempty (ball 0 1) isOpen_ball
      ⟨0, mem_ball_self one_pos⟩
    have : 1 < ‖f z‖ := hUc ⟨hz.1, hz.2⟩
    rw [mem_ball_zero_iff] at hz1
    linarith
  exact ⟨hmero, (tendsto_cobounded_iff_meromorphicOrderAt_neg hmero).1 hlim⟩
