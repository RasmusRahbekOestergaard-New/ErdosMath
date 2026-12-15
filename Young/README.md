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

## 2. Matthew Young's hybrid large sieve (in progress: stage 1 done)

M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith.
(2024), doi 10.4064/aa230213-1-1, arXiv 2208.03358. Its Theorem 1.1 is the hybrid bound used by
the 158/156 bounded gap manuscripts (see [Bounded gaps research](../BoundedGapsResearch)):

    ∫_{T/2 ≤ |t| ≤ T} Σ*_{Q/2 < q ≤ Q, (q,k)=1} Σ_{θ mod k} |Σ_{N/2 < ab ≤ N, (a,b)=1} α_{a,b} (χθ)(a) (χθ)‾(b) (a/b)^{it}|² dt
        ≪_ε (QkTN)^ε (Q²kT + N) ‖α‖²,

χ primitive mod q. Not formalised anywhere as far as we know. It will live in its own folder on
the [Elliott–Halberstam](../ElliottHalberstam) toolchain, whose classical large sieve (additive
and primitive-character forms) is the starting point. Stages:

1. **Statement and trivial bound (done).**
   - [`Hybrid/Discrete.lean`](Young/Hybrid/Discrete.lean): the large sieve for the family χθ
     (χ primitive mod q ≤ Q with (q, k) = 1, θ any character mod k), with Q²k rather than (Qk)²:
     `largeSieve_family`, ≤ (4N + 5Q²k + 4)‖a‖². Built on the classical large sieve of
     [Elliott–Halberstam](../ElliottHalberstam), which this folder now imports.
   - [`Hybrid/Gaussian.lean`](Young/Hybrid/Gaussian.lean): a Gaussian form of Gallagher's lemma,
     ∫ e^{−πt²/T²}|∑ d_n e^{itλ_n}|² dt = (T²/π) ∫ |∑ d_n e^{−a(x−λ_n)²}|² dx (`kernel_identity`),
     which avoids Plancherel for step functions.
   - [`Hybrid/HybridSieve.lean`](Young/Hybrid/HybridSieve.lean): the hybrid large sieve for the
     family, ∫_{−T}^{T} ∑ |∑_{n ≤ N} c_n χθ(n) n^{it}|² dt ≤ 3100 (1 + log T)(Q²kT + N)‖c‖²
     (`hybridLargeSieve`).
   - [`Hybrid/Statement.lean`](Young/Hybrid/Statement.lean): Young's norm (1.3) and the
     statements of Theorems 1.1, 1.5 and 1.6 (`Theorem11`, `Theorem15`, `Theorem16`). The maxima
     Δ' and Δ̄ are phrased as hypotheses `Δ' ≤ D`, so no suprema are needed. The arXiv text prints
     the t-range of (1.3) two ways; we use T/2 ≤ |t| ≤ T.
   - [`Hybrid/Trivial.lean`](Young/Hybrid/Trivial.lean): the trivial bound (1.5),
     Δ ≤ 6200 (1 + log N)(1 + log T)(Q²kT√N + N) (`trivial_bound`).
2. **The bootstrap (Section 2).** The prime monotonicity lemmas 2.1 and 2.2, Lemmas 2.3–2.4,
   Propositions 2.5–2.6 and the iteration e ↦ 2 − 1/e. Output: a Lean proof that Theorems 1.5 and
   1.6 imply Theorem 1.1, with no other hypotheses. This pins down exactly what the analytic
   sections must supply.
3. **Theorem 1.6** (family-average side, Section 5): character orthogonality, divisor switching,
   Mellin inversion and a contour shift.
4. **Theorem 1.5** (functional-equation side, Section 4): the functional equation of Dirichlet
   L-functions (in Mathlib), Stirling-type bounds for the gamma factors, Mellin inversion and two
   contour shifts. The largest stage.
