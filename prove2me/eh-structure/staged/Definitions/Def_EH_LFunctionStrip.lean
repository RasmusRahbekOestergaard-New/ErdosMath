import Mathlib
import Definitions.Def_EH_DirichletSeriesBounds

open Finset Filter Topology

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

/-- `S(n) = ∑_{1 ≤ m ≤ n} Φ(m)`. -/
noncomputable def periodicSum (Φ : ZMod q → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ Ico 1 (n + 1), Φ (m : ZMod q)

/-- `n^{-s} − (n + 1)^{-s}`. -/
noncomputable def cpowDiff (n : ℕ) (s : ℂ) : ℂ := (n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)

/-- The series `∑_{n ≥ 1} S(n) (n^{-s} − (n + 1)^{-s})`. -/
noncomputable def stripSeries (Φ : ZMod q → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, periodicSum Φ (n + 1) * cpowDiff (n + 1) s

end ElliottHalberstam
