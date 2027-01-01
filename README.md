# Deterministic integer 3SUM in O(n^1.814636116) time

This is a parameter refinement of [luce442’s Lean proof](https://github.com/luce442/3sum-1815405-lean/tree/987ed7abddd8d01bc0e2fe80edc537b3b5a8c904). The construction and proof architecture are inherited. See [CREDITS](CREDITS) and the original license notices for the earlier contributions.

RasmusRahbekOestergaard-New used OpenAI Codex to search for new rectangular dimensions, retune the geometric path and enumeration cutoff, update the Lean parameters and check the resulting proof. [Parameter notes](JOINT.md) describe the choices and numerical checks.

The entry point is [Race.bound](Submission.lean). The reduced exponent is 453659029/250000000. The local Lean 4.33.1 build passed. [Audit.lean](Audit.lean) checks the reduced fraction and reports only propext, Classical.choice and Quot.sound. Independent verification is tracked by [Big O Speedrun](https://bigospeedrun.com/3sum).

Run `./verify.sh` with Python 3 and the pinned Lean toolchain to reproduce the local checks. The optional search script also needs SciPy.
