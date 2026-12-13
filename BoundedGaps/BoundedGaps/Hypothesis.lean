import PrimeGapsTheory.NumberTheory.BombieriVinogradov
import ElliottHalberstam.PrimeGapsBridge

/-!
# Discharging the Bombieri–Vinogradov hypothesis of PrimeGapsLib

PrimeGapsLib carries the Bombieri–Vinogradov theorem as a hypothesis `BombieriVinogradov`.
`ElliottHalberstam.primeGapsBombieriVinogradov` proves a verbatim copy of it (from PrimeGapsLib's
Mathlib-only statement file) from our unconditional `bombieriVinogradov`. The copy and the
original unfold to the same term, so the proof below is the bridge itself.
-/

/-- **The Bombieri–Vinogradov theorem**, in the exact form PrimeGapsLib assumes. -/
theorem bombieriVinogradov_primeGaps : BombieriVinogradov :=
  ElliottHalberstam.primeGapsBombieriVinogradov
