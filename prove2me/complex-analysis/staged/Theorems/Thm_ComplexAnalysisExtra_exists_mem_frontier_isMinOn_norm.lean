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

open Complex Filter Topology Metric Set Function
open scoped ComplexConjugate

theorem ComplexAnalysisExtra.exists_mem_frontier_isMinOn_norm {f : ℂ → ℂ} {U : Set ℂ} (hb : Bornology.IsBounded U)
    (hne : U.Nonempty) (hd : DiffContOnCl ℂ f U) (h0 : ∀ z ∈ closure U, f z ≠ 0) :
    ∃ z ∈ frontier U, IsMinOn (norm ∘ f) (closure U) z := by sorry
