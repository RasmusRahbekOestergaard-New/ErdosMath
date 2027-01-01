import Submission.Close.Draw.Mean
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Abel

/-! Translation witnesses for uniform finite images. Only the
difference of two evaluations needs to map onto the target. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open scoped Classical
namespace Close.Draw
open Finset

variable {X Y : Type}
variable {Z : Type}

def Uniform [Fintype X] [Fintype Y] (f : X → Y) :=
  ∀ u : Y → ℝ, avg univ (fun x => u (f x)) = avg univ u

section
variable [Fintype X] [Fintype Y] [Fintype Z]

theorem single {f : X → Y} (h : Uniform f) (y : Y) :
    avg univ (fun x => ind (f x = y)) = 1 / num Y :=
  (h (fun z => ind (z=y))).trans (atom y)

theorem pair [Nonempty X] [Nonempty Y] (f : X → ℝ) (g : Y → ℝ) :
    avg univ (fun z : X × Y => f z.1 * g z.2) = avg univ f * avg univ g := by
  rw [prod]
  simp_rw [left]
  rw [right]

theorem independent {f : X → Z} {g : Y → Z} (h : Uniform f) [Nonempty Y] (u : Z → Z → ℝ) :
    avg univ (fun z : X × Y => u (f z.1) (g z.2)) =
      avg univ (fun x : Z => avg univ (fun y : Y => u x (g y))) := by
  rw [prod]
  exact h (fun x => avg univ (fun y : Y => u x (g y)))

theorem uniform_shift [Nonempty X] [AddCommGroup Y] (f : X → Y)
    (h : ∀ y : Y, ∃ e : Equiv.Perm X, ∀ x, f (e x) = f x + y) : Uniform f := by
  intro u
  have same (y : Y) :
      avg univ (fun x => u (f x + y)) = avg univ (fun x => u (f x)) := by
    obtain ⟨e,he⟩ := h y
    simp_rw [← he]
    exact reindex e (fun x => u (f x))
  have k := swap (univ : Finset Y) (univ : Finset X) (fun y x => u (f x + y))
  have v (x : X) : avg univ (fun y => u (f x + y)) = avg univ u :=
    reindex (Equiv.addLeft (f x)) u
  simp_rw [same,v] at k
  rw [const univ_nonempty,const univ_nonempty] at k
  exact k

theorem uniform_add [AddCommGroup X] [AddCommGroup Y] (f : X → Y)
    (h : ∀ y : Y, ∃ a : X, ∀ x, f (x+a) = f x + y) : Uniform f := by
  apply uniform_shift
  intro y
  obtain ⟨a,e⟩ := h y
  exact ⟨Equiv.addRight a,e⟩

theorem balanced [AddCommGroup Y] {f g : X → Y}
    (h : Uniform (fun x => f x - g x)) :
    avg univ (fun x => ind (f x = g x)) = 1/num Y := by
  simpa only [sub_eq_zero] using single h 0

end

end Close.Draw
