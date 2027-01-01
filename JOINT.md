# Candidate bound for deterministic integer 3SUM

Based on [luce442's submission](https://github.com/luce442/3sum-1815405-lean/tree/987ed7abddd8d01bc0e2fe80edc537b3b5a8c904). The original credits and licenses apply. Lean 4.33.1 built this adaptation locally (10,608 jobs). Audit.lean checked the reduced fraction 453659029/250000000 and reported only propext, Classical.choice and Quot.sound for Race.bound. Independent leaderboard verification remains pending. The upstream verification report was omitted because it covers different code.

Run `python3 search_joint.py` with SciPy to explore the continuous parameters. Run `python3 check_joint.py` with standard Python to check the chosen rational constants. For formal checking, use the pinned toolchain and mathlib revision, run `lake exe cache get` and `lake build Submission`, and audit the axioms of `Race.bound`.

## Why the ratio can exceed one

In Trial/Atlas.lean, take positive integers i, j, k. Rectangle.discrete_bound gives coefficients ij, ik, jk. After division by ij they are 1, k/j, k/i. The normalized price is (i+j+k)²/(4ij). With nu = k/i and xi = k/j, this is precisely matrixFormula nu xi. No ordering of j and k occurs in the discrete theorem. The old matrix_order lemma was unused. The revised lemma records the new ordering. The path validity and endpoint estimates still need independent checks, which are included in check_joint.py.

## Search and rounding

With xi capped at 1 the best continuous exponent found was about 1.815007281. Allowing xi above 1 gave about 1.81463611246. These are local numerical results. The two shorter weights coincide to numerical precision at the latter solution. Rounding them outward leaves a gap of 10⁻¹⁴. The original symmetric center bound can cover both with the larger weight. This avoids reliance on the previous candidate's asymmetric center lemma.

The chosen cutoff is 0.185363887. The two charges are 1.814636113132 for the core plus tail and 1.814636113242000110 for enumeration. The internal allowance is 1.8146361135. Packing and simulation leave a proposed final exponent of 1.814636116. A smaller exponent alone does not establish a practical speedup.
