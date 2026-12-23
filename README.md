# Integer 3SUM • 15-cone verification branch

Candidate for the deterministic word-RAM benchmark. Check the Actions result for this commit before citing the bound. The exact target is

    5726955390640006145986048697141582583517 / 3148426670490754304737137110053917138137

The upward-rounded decimal is 1.818989606560323404. Race.improves compares the fraction with the five-cone result at 6f4dcb978063164ceafb5fbc86b76bfc19cba97e. The schedule delta is −3342230 in units of 10⁻¹⁵.

Submission/Chord/FanGrid.lean handles the piecewise-linear boundary and the real-valued transfer estimates. Each sector uses three homogeneous coordinates and a kernel-checked polynomial. The FanPart modules certify rational rectangles. Adaptive joins their roots over 15 strips and the right tail. Retune uses this cover for the central cell. The probability distributions and benchmark are unchanged.

Run with Lean 4.33.1 and the pinned Mathlib dependency.

    sha256sum --quiet -c SourceSHA256.txt
    python3 audit.py
    lake exe cache get
    lake build Submission
    lake env lean VerifyTarget.lean

The final two commands check the algorithm theorem and its exact type and axiom dependencies. Arithmetic checks alone do not establish this result. The previous five-cone scripts and logs are historical material. See NOTICE, UPSTREAM.md, and PROOF.md for attribution and background.
