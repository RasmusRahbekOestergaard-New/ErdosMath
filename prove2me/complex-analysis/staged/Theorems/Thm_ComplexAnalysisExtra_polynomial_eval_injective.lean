import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.RootsOfUnity.Complex

open Complex Filter Topology Metric Set Function

theorem ComplexAnalysisExtra.polynomial_eval_injective {p : Polynomial ℂ} (hp : Injective p.eval) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z, p.eval z = a * z + b := by sorry
