# A 245 ppm row bias for integer 3SUM

This is a candidate refinement of [Luka Spinoti’s implementation](https://github.com/LSpinoti/3sum-bound/tree/ed5aa45c3e3636a1e04d7ddba72863fae1351e86) of Tao He’s algorithm. The word RAM, three distinct positions and correctness conditions in Submission/EndStatement.lean are unchanged. See NOTICE, UPSTREAM.md, UPSTREAM-PROOF.md and the source headers for authorship. The upstream verification receipt applies to Spinoti’s original commit only.

## Candidate result

Race.bound in Submission.lean targets 90949480617/50000000000 = 1.81898961234. The proposed internal RAM rate is approximately 1.81898961233617361092. The stated exponent is about 1.58617 × 10⁻⁹ below Spinoti’s fraction. This comparison concerns asymptotic exponents only.

## What changed

For a row of length k with j ones, the new per-word probability is

    2^(-k) (1 + (245/1000000) ((2j-k)^2 - k)/2).

The source law and multiplicities stay fixed. The pair table uses the weighted convolution of the two bit-count laws. The resulting row loss is about 88.52311445 billionths and the pair saving is 704.68216059 billionths. Against Tao He’s earlier baseline, the new certificate allocates 88.56 billionths for row loss, shortens the color prefix by 88.60 and allocates 276.95 additional billionths of pair saving.

The geometric coefficients (l,m,u,v,w,K) in Submission/Chord/Retune.lean decrease from the original Mirror.dims by (44.30,0,44.30,146.20,44.30,130.71) billionths after normalization. The certificate uses ten successive tests of Room. A failed test bounds the next pair of ratios, allowing a smaller norm multiplier. The last test covers all remaining cases. The internal time exponent decreases by 42.10 billionths from Tao He’s baseline, compared with 40.51 in Spinoti’s implementation.

## Validation

The three standalone Lean checks passed locally under Lean 4.33.1. CheckGeometry.lean isolates the ten-case Reprice theorem. CheckBills.lean checks the table encodings and seven weighted bounds. CheckNumbers.lean checks 16 cost inequalities, rounding and the strict improvement. The Python audit independently regenerates the probability tables and compares exact rational rates. These checks cover separate parts of the argument. Lean 4.33.1 compiled the full import closure locally with the pinned Mathlib cache. See validation.txt for the local check. Independent leaderboard verification is separate.

## Reproduction

Use the pinned toolchain and Mathlib revision in this directory.

```sh
lake exe cache get
python3 audit.py
lake build Submission.Phase.Power
lake env lean CheckBills.lean
lake env lean CheckGeometry.lean
lake env lean CheckNumbers.lean
LEAN_NUM_THREADS=2 lake build Submission
lake env lean Submission.lean
```

The last two commands check the integrated declaration and print the axiom dependencies. The standalone checks have their own namespaces or independent environments and are never imported by the solver. 

## Attribution

Rasmus Østergaard directed the search for a smaller exponent. OpenAI Codex selected the new parameters, generated the Lean changes and ran the local checks. The solver is adapted from Luka Spinoti and Tao He. The upstream Apache 2.0 notices are retained. On the ErdosMath branch, LICENSE-3SUM and NOTICE apply to the 3SUM sources.
