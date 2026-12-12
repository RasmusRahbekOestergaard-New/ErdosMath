import Rudin

/-!
# Check against the official statement

The statement below is copied verbatim from `FormalConjectures/ErdosProblems/910.lean` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(unchanged as of commit `80b5e12`, 2026-12-12). It is universe-polymorphic: CH is assumed for
`Cardinal.{u}` with `u` arbitrary. `Erdos910.Rudin.rudin_CH` has exactly this statement, so the
proof is `exact`. Building this file checks it; the `#print axioms` line shows that only the
standard axioms are used.
-/

open scoped Cardinal

namespace Erdos910

theorem erdos_910.variants.rudin_CH :
    (ℵ₁ = 𝔠) → ∃ M : Set (EuclideanSpace ℝ (Fin 2)), IsConnected M ∧ M.Nontrivial ∧
      ∀ N ⊆ M, IsConnected N → N.Nontrivial → (M \ N).Countable := by
  exact Erdos910.Rudin.rudin_CH

end Erdos910

/-- info: 'Erdos910.erdos_910.variants.rudin_CH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos910.erdos_910.variants.rudin_CH
