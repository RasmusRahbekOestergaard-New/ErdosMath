# Integer 3SUM with row-specific probabilities

The exact exponent in `Race.bound` is

    790593980636948474884085622536244246007 / 434633588770017397027958389031276486478

Its decimal expansion begins **1.8189896065655534031474071491133305736802…**. For a strict upper bound with 18 decimal places use **1.818989606565553404**. The first 18 digits alone round down.

`Submission.lean` proves the benchmark theorem and `Race.improves`, the strict comparison with the previous 220 ppm exponent of 1.818989606568553403…. `VerifyTarget.lean` checks the exact type and both decimal inequalities. `Race.below60657` proves that the exponent is strictly below 1.81898960657. The local verification used an incremental build. See Verification.txt for scope and axiom checks. External verification is separate.

## Reproduce the proof

Use Lean 4.33.1 with the pinned Mathlib dependency and Python 3.11 or newer. From the extracted project root run

```sh
sha256sum -c --quiet SourceSHA256.txt
lean -DautoImplicit=false CheckNumbers.lean
python3 audit.py
lake exe cache get
LEAN_NUM_THREADS=2 lake build Submission
lake env lean VerifyTarget.lean
```

The Python audit checks the tables, the benchmark file hash and the rate comparisons. The full Lean build is required to verify the algorithmic theorem. The source archive excludes compiled objects. The separate checkpoint includes them for local reuse.

See SEARCH.md for the adaptive proof and reproduction of the search. BREAK.md, UPDATE.md and other earlier notes describe previous versions. See NOTICE, LICENSE, UPSTREAM.md and Chen-README.md for attribution.
