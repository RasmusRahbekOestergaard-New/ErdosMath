# Integer 3SUM • five-cone Lean proof

**Full Lean build passed on December 23, 2026.** [Verified source](https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/6f4dcb978063164ceafb5fbc86b76bfc19cba97e) · [GitHub Actions build and theorem checks](https://github.com/RasmusRahbekOestergaard-New/ErdosMath/actions/runs/51329705465/job/158573490484)

Lean checked all 9,648 build jobs and the exact type in VerifyTarget.lean. Both Race.bound and Race.improves report only propext, Classical.choice and Quot.sound. External leaderboard verification is separate.

The deterministic word-RAM exponent proved here is

    7664170733726644347023833224375176731134 / 4213421949238103282808948853233199893911

Its upward-rounded 18-place decimal is **1.818989606562553404**. The comparison in Race.improves is with [the prior RowTilt result](https://github.com/RasmusRahbekOestergaard-New/ErdosMath/tree/fb6d84a3147fb216980159cda25cd110622cfda7). This is an improvement of approximately 3 × 10⁻¹².

The candidate keeps the row distributions and changes the schedule by 3000 units of 10⁻¹⁵. In Submission/Chord/Adaptive.lean the diagonal now ends at (10180,1466,10000). For A = (9132,1363,10000) and B = (10180,1466,10000), split along A+B, A+2B, A+3B and A+4B. The remaining transfer uses 1681 terminal rectangles. The benchmark definition is unchanged.

## Check this candidate

Use the pinned Lean and Mathlib versions and Python 3.11 or newer.

```sh
sha256sum --quiet -c SourceSHA256.txt
python3 audit.py
lean -DautoImplicit=false CheckNumbers.lean
lake exe cache get
LEAN_NUM_THREADS=2 lake build Submission
lake env lean VerifyTarget.lean
```

The numerical checks alone do not establish the running time. VerifyTarget checks the exact type of Race.bound and the decimal enclosure. Inspect the printed axioms. The inherited search scripts, verification logs and design notes describe earlier work. See LICENSE, NOTICE and UPSTREAM.md for attribution.

## Standalone geometry checks

Run `sh check.sh` with the pinned Lean and Python. It extracts the polynomial coefficients and rational rectangle tree from this branch and kernel-checks them independently of Mathlib. The generated CheckCones.lean and CheckTree.lean files are temporary. These checks complement the full build.
