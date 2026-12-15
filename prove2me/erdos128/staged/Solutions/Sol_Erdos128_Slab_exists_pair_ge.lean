import Mathlib
import Definitions.Def_E128_StrongSlab

section
namespace Erdos128.Slab

open Finset

noncomputable section

theorem sum_five (f : Fin 5 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 := Fin.sum_univ_five f

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable (c : Fin 5 → V)

variable {G c}

end

end Erdos128.Slab
end

section
namespace Erdos128.Slab

open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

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
theorem solution {x : V → ℝ} (hx1 : ∑ v, x v = 1) (f : V → Fin 5) :
    ∃ i, 2 / 5 ≤ mass f x i + mass f x (i + 2) := by
  have hs := mass_sum hx1 f
  rw [sum_five] at hs
  by_contra h
  push Not at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp only [show (0 : Fin 5) + 2 = 2 from rfl, show (1 : Fin 5) + 2 = 3 from rfl,
    show (2 : Fin 5) + 2 = 4 from rfl, show (3 : Fin 5) + 2 = 0 from rfl,
    show (4 : Fin 5) + 2 = 1 from rfl] at h0 h1 h2 h3 h4
  linarith
