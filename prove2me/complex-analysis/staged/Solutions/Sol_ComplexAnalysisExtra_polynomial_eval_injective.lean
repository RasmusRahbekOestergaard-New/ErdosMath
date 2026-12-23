import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.RootsOfUnity.Complex

open Complex Filter Topology Metric Set Function

theorem solution {p : Polynomial ℂ} (hp : Injective p.eval) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z, p.eval z = a * z + b := by
  classical
  set q := p - Polynomial.C (p.eval 0) with hq
  have hqeval : ∀ z, q.eval z = p.eval z - p.eval 0 := by simp [hq]
  have hq0 : q ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 1) h
    rw [hqeval, Polynomial.eval_zero, sub_eq_zero] at this
    exact one_ne_zero (hp this)
  have hroots : q.roots = Multiset.replicate q.natDegree 0 := by
    rw [Multiset.eq_replicate]
    refine ⟨IsAlgClosed.card_roots_eq_natDegree, fun b hb => ?_⟩
    rw [Polynomial.mem_roots hq0, Polynomial.IsRoot, hqeval, sub_eq_zero] at hb
    exact hp hb
  set m := q.natDegree
  have hqform : ∀ z, q.eval z = q.leadingCoeff * z ^ m := by
    intro z
    rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := q)), hroots]
    simp
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hq0
  have hpform : ∀ z, p.eval z = q.leadingCoeff * z ^ m + p.eval 0 := by
    intro z; have := hqform z; rw [hqeval] at this; linear_combination this
  have hm0 : m ≠ 0 := by
    intro h
    have := hp (show p.eval 0 = p.eval 1 by rw [hpform 0, hpform 1, h]; simp)
    exact zero_ne_one this
  have hm1 : m = 1 := by
    by_contra h
    have hprim := Complex.isPrimitiveRoot_exp m hm0
    have hne := hprim.ne_one (by omega)
    apply hne
    apply hp
    show p.eval _ = p.eval _
    rw [hpform (cexp _), hpform 1, hprim.pow_eq_one, one_pow]
  exact ⟨q.leadingCoeff, p.eval 0, hlc, fun z => by rw [hpform, hm1, pow_one]⟩
