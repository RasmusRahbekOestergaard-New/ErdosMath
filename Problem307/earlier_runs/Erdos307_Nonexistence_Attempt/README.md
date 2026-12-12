# Erdős 307: incomplete nonexistence attempt

Start with PROOF_ATTEMPT.md. It explains the correct starting reduction, the failed uniform-size argument, why fixed-core descent cannot work, and the exact unresolved gap.

There is no complete proof of nonexistence in this package. The two Lean files contain checked partial lemmas and a known obstruction to a naive proof. A Python script independently verifies the large numerical witness without requiring the primality of its large cofactor.

Files:
- PROOF_ATTEMPT.md: mathematical reasoning and limitations.
- FailedContraction.lean: finite prime checks and the failure of uniform two-step contraction under arithmetic-derivative axioms.
- TailCompletion.lean: fixed-core elimination, uniqueness and the obstruction to shrinking only the tails.
- verify_counterexample.py and counterexample_data.json: independent exact arithmetic.
- verification.txt: successful Lean compiler output.
- lean-toolchain: pinned Lean version.
