import Mathlib
import Definitions.Def_E128_StrongSlab
import Theorems.Thm_Erdos128_Slab_c5_lemma
import Theorems.Thm_Erdos128_Slab_pullback_gen

section
namespace Erdos128.Slab

open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

omit [DecidableEq V] in
theorem mass_nonneg {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (f : V → Fin 5) (j : Fin 5) :
    0 ≤ mass f x j :=
  sum_nonneg fun v _ => by split_ifs <;> simp [hx0 v]

omit [DecidableEq V] in
theorem mass_sum {x : V → ℝ} (hx1 : ∑ v, x v = 1) (f : V → Fin 5) : ∑ j, mass f x j = 1 := by
  unfold mass; rw [sum_comm, ← hx1]
  exact sum_congr rfl fun v _ => by simp

end

end Erdos128.Slab
end

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {G}
omit [DecidableEq V] in
theorem solution {x : V → ℝ} (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (f : V → Fin 5) (i₀ : Fin 5) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧
      edgeW G y ≤ max 0 (1 / 50 - 3 / 20 * (mass f x i₀ + mass f x (i₀ + 2) - 2 / 5)) +
        badIn G f univ x := by
  obtain ⟨z, hz, hzs, he⟩ := c5_lemma (mass f x) (mass_nonneg hx0 f) (mass_sum hx1 f) i₀
  obtain ⟨y, hy, hys, hyw⟩ := pullback_gen (G := G) hx0 f z hz hzs univ (fun j _ => mem_univ j)
  exact ⟨y, hy, hys, by linarith⟩
