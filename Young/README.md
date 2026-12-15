# Young's theorems

Not an Erdős problem. Lean proofs of results named after Young that are not in Mathlib.

## 1. Young's convolution inequality (done)

For `1 ≤ p, q, r ≤ ∞` with `1/p + 1/q = 1/r + 1`,

    ‖f ⋆ g‖_r ≤ ‖f‖_p ‖g‖_q.

- [`Young/Convolution.lean`](Young/Convolution.lean): the statement for scalar-valued functions on
  any locally compact, second countable group with a Haar measure
  (`Young.eLpNorm_convolution_le`), and the discrete form on a countable discrete group with
  counting measure, such as `ℤ` or `ZMod q`, where the convolution is `∑ y, f y * g (x - y)`
  (`Young.eLpNorm_convolution_count_le`). It also proves that counting measure on such a group is
  a Haar measure, which Mathlib does not state.
- [`Young/Carleson/`](Young/Carleson): the proof, copied from the
  [Carleson project](https://github.com/fpvandoorn/carleson) (Apache 2.0, © its authors),
  `Carleson/ToMathlib/MeasureTheory/Integral/MeanInequalities.lean` and the nine `ToMathlib` files
  it imports, at commit `3778cdb`. The only change is the module prefix
  (`Carleson.ToMathlib.` → `Young.Carleson.`). Those files also contain the version for a general
  bilinear map `L` (`ENNReal.eLpNorm_convolution_le_enorm_mul`) and for periodic functions on an
  interval (`ENNReal.eLpNorm_Ioc_convolution_le_enorm_mul`).

`lake build` checks everything; [`Audit.lean`](Audit.lean) prints the axioms of the main theorems
(only `propext`, `Classical.choice`, `Quot.sound`). This folder pins the same Lean and Mathlib as
the Carleson project (Lean v4.36.0-rc1), newer than the other folders here.

## 2. Matthew Young's hybrid large sieve (planned)

The hybrid large sieve (arXiv 2208.03358, Acta Arithmetica 2024), used by the 158/156 bounded
gap manuscripts (see [Bounded gaps research](../BoundedGapsResearch)). Not formalised anywhere
as far as we know. The classical large sieve, in additive and multiplicative (primitive
character) form, is already proved in [Elliott–Halberstam](../ElliottHalberstam)
(`LargeSieve.lean`, `LargeSieveCharacters.lean`) and is the starting point.
