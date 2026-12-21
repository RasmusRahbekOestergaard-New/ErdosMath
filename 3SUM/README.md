# Integer 3SUM below 1.81898961

Locally Lean-checked exponent **1.8189896099025534031474071491133305736802…**

The statement is Race.bound in Submission.lean. See BREAK.md for the argument and Checks.txt for the arithmetic audit. Race.belowTarget compares the exact fraction to 181898961/100000000. The full entry point compiled locally using an incremental build. VerifyTarget.lean independently imports Submission and checks both theorem types. See Verification.txt for the verification scope and axiom output. External leaderboard verification is separate.

## Reproduction

Use Lean 4.33.1 with the pinned Mathlib version and Python 3.11 or newer.

```sh
lean -DautoImplicit=false CheckNumbers.lean
python3 audit.py
lake exe cache get
LEAN_NUM_THREADS=2 lake build Submission
lake env lean Submission.lean
lake env lean VerifyTarget.lean
```

The full build includes the original large polynomial certificates. No precompiled Lean objects are distributed in this source archive. See LICENSE, NOTICE and Chen-README.md for the upstream attribution.
