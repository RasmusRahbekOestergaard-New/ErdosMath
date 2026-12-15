import Mathlib
import Definitions.Def_AR_Basic

open Finset

namespace AugmentedRank

variable {n : ℕ}

/-- The column `(aⱼ mod 2, 1) ∈ 𝔽₂^{n+1}` of a square-free generator with support `e`; the extra
coordinate `none` is the appended row of ones. -/
def augCol (e : Finset (Fin n)) : Option (Fin n) → ZMod 2
  | none => 1
  | some i => if i ∈ e then 1 else 0

variable (E : Finset (Finset (Fin n)))

/-- The augmented matrix `Ã`: the exponent matrix of the generators reduced mod 2, with a row of
ones appended (rows indexed by `Option (Fin n)`, the extra row being `none`). -/
def augMatrix : Matrix (Option (Fin n)) E (ZMod 2) := fun r e => augCol e.1 r

/-- `r(I) = rank_{𝔽₂} Ã`. -/
noncomputable def augRank : ℕ := (augMatrix E).rank

/-- `N(I) = ⌈r(I)/2⌉`. -/
noncomputable def bound : ℕ := (augRank E + 1) / 2

variable {E}

end AugmentedRank
