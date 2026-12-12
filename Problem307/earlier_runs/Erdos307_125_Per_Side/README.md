# Exactly 125 primes per side: excluded for all primes

Read PROOF.md for the complete mathematical proof. It uses disjointness, parity and an exact finite reciprocal bound. There was no need for a gigantic candidate-pair brute-force run.

The two Lean files check the parity lemma and the finite arithmetic bounds. The entire universal prime-set theorem is not packaged as one fully formalized Lean theorem; the remaining standard steps are given in the written proof. No solution of unrestricted Erdős problem 307 is claimed.

Run:

```sh
lean Parity.lean
lean FiniteBounds.lean
python verify_bounds.py
```

The included lean-toolchain file pins Lean 4.36.0. Mathlib and third-party Python packages are not required. Verification output is in verification.txt; exact finite data are in exact_bounds.json.
