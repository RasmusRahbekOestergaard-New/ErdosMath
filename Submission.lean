/- Modified for the row-specific search. See SEARCH.md. -/
/- Revised for the localized price bound. See BREAK.md. -/
/- Modified 2026-12-21 for a tighter 248 ppm schedule. See UPDATE.md. -/
/- Modified 2026-12-20 by Jerry Jiaheng Chen (@CubeJerry) with Google Antigravity
   for a 248 ppm row bias and tangent-ray repricing. See README.md and NOTICE. -/
/- Luka Spinoti (@LSpinoti) is the lead author of the 1.818989614 improvement.
OpenAI Codex generated the two-sided bias argument, Lean changes and checks.
This extends Tao He's construction and proof at HtBest/3sum-bound@1fb7e2d.
See PROOF.md and UPSTREAM.md for the argument and earlier contributions. -/
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE.
Proves the 3SUM exponent
5726955390640006145986048697141582583517/3148426670490754304737137110053917138137
(about 1.8189896065603234, the least fraction above the RAM rate with a numerator below 10^40; see Submission/Joint/Rounding.lean). The algorithm reduces integer 3SUM to counting over a
finite abelian group (Submission/Offset, Submission/Joint) and evaluates the
counts with a compressed tensor product whose asymptotic rank is bounded
geometrically: signed nested subgroup boxes with zero direct width
(Submission/Shell), seven-position sites with two biased count laws
(Submission/Phase, Submission/Tilt), a color prefix (Submission/Paint), and a
strengthened variance test for the placement (Submission/Chord,
Submission/Curve). The method builds on Section 6 of Yilin Liu,
"Deterministic Algorithms for 3SUM and Min-Plus Convolution over the Reals",
hexagon:2612.02029v1, and the variance bound in Appendix B of Liu's
hexagon:2612.01673v1; no result of these manuscripts is assumed. The
geometric rank bounds and the matrix multiplication bound come from OpenAI's
Lean development (openai/math, adapted in Submission/OAI; Apache-2.0, see
Submission/OAI/LICENSE). The RAM compiler, signed-digit lift and row search
(Submission/Boost) are from the earlier version of this repository, which builds
on mvp593/math at 38f05b9eeec5ea9491bd31ed9270068eb155f87e. The original
benchmark is by Anthropic, based on Alman and Vassilevska Williams.
-/
import Submission.Curve.Places
import Submission.Paint.Parameters
import Submission.Joint.Rounding

theorem Race.bound : EndStatement.ThreeSum.SolvedInTime ((5726955390640006145986048697141582583517 : Rat) / 3148426670490754304737137110053917138137) :=
  Boost.Paint.paid Boost.Curve.placed

#print axioms Race.bound

theorem Race.improves :
    (5726955390640006145986048697141582583517 : Rat) / 3148426670490754304737137110053917138137 <
    (7664170733726644347023833224375176731134 : Rat) / 4213421949238103282808948853233199893911 := by
  decide +kernel

#print axioms Race.improves

/-- The target is `Boost.Joint.Rounding.upper`: strictly above the exact RAM rate,
and no rational above that rate with a numerator below `10^40` is smaller. -/
theorem Race.sharp : ((5726955390640006145986048697141582583517 : Rat) / 3148426670490754304737137110053917138137) =
    Boost.Joint.Rounding.upper ∧ Boost.Joint.Rounding.rate < Boost.Joint.Rounding.upper :=
  ⟨rfl, Boost.Joint.Rounding.strict⟩

#print axioms Race.sharp
#print axioms Boost.Joint.Rounding.optimal

theorem Race.belowTarget :
    (5726955390640006145986048697141582583517 : Rat) / 3148426670490754304737137110053917138137 <
    (181898961 : Rat) / 100000000 := by
  decide +kernel

#print axioms Race.belowTarget

theorem Race.below60657 :
    (5726955390640006145986048697141582583517 : Rat) / 3148426670490754304737137110053917138137 <
    (181898960657 : Rat) / 100000000000 := by
  decide +kernel

#print axioms Race.below60657
