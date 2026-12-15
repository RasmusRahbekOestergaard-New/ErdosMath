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

M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith.
(2024), doi 10.4064/aa230213-1-1, arXiv 2208.03358. Its Theorem 1.1 is the hybrid bound used by
the 158/156 bounded gap manuscripts (see [Bounded gaps research](../BoundedGapsResearch)):

    ∫_{T/2 ≤ |t| ≤ T} Σ*_{Q/2 < q ≤ Q, (q,k)=1} Σ_{θ mod k} |Σ_{N/2 < ab ≤ N, (a,b)=1} α_{a,b} (χθ)(a) (χθ)‾(b) (a/b)^{it}|² dt
        ≪_ε (QkTN)^ε (Q²kT + N) ‖α‖²,

χ primitive mod q. Not formalised anywhere as far as we know. It will live in its own folder on
the [Elliott–Halberstam](../ElliottHalberstam) toolchain, whose classical large sieve (additive
and primitive-character forms) is the starting point. Stages:

1. **Statement and trivial bound.** Define the norm Δ(Q, k, T, N) and state Theorem 1.1 and the
   two recursive estimates (Theorems 1.5 and 1.6) as Lean propositions. Prove the trivial bound
   (1.5), Δ ≪ Q²kT√N + N log N, from Gallagher's hybrid large sieve, which needs proving first.
2. **The bootstrap (Section 2).** The prime monotonicity lemmas 2.1 and 2.2, Lemmas 2.3–2.4,
   Propositions 2.5–2.6 and the iteration e ↦ 2 − 1/e. Output: a Lean proof that Theorems 1.5 and
   1.6 imply Theorem 1.1, with no other hypotheses. This pins down exactly what the analytic
   sections must supply.
3. **Theorem 1.6** (family-average side, Section 5): character orthogonality, divisor switching,
   Mellin inversion and a contour shift.
4. **Theorem 1.5** (functional-equation side, Section 4): the functional equation of Dirichlet
   L-functions (in Mathlib), Stirling-type bounds for the gamma factors, Mellin inversion and two
   contour shifts. The largest stage.
