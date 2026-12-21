# A two-sided bound for seven-position masks

This lemma improves one estimate in the integer 3SUM construction. It makes no claim of a new overall time exponent.

## What changes

In Submission/Tilt/Anti.lean the cost of a pair of masks is bounded using only the number of marked positions in the first mask. Both masks have the same prescribed histogram across sites, even when they assign different types to individual sites. This allows a product bound using both histograms.

For source sizes 1, 2, 3 and 4 respectively use the rational factors

    q = (123718, 86603, 70107, 57736) / 100000.

The local theorem averages 2 raised to minus the overlap over seven rotations. It verifies an upper bound of q(b) q(c) for all 576 ordered pairs of types and frames. The first factor can exceed one because the full histogram is fixed. Multiplying over all sites and applying the histogram identity separately to each side gives the improvement.

For N = 10^99 n the previous bound was about 2^(-0.04498075 N). The new bound is 2^(-0.17175 N). The coefficients here use N for normalization. N is unrelated to the length of the 3SUM input.

## Consequence and limitation

The familyBound theorem handles costs satisfying the pointwise upper bound of Shell.arm_small. With the existing tag budget it allows drop up to about 0.12776925 N in this average-cost estimate. The old lemma used 0.001 N. The algorithm actually uses about 0.00000398081 N. The source filter in Submission/Phase/Offer.lean independently constrains drop through its pay inequality. Increasing the average-cost allowance alone cannot justify raising the final saving.

## Verification

Mini.lean includes the required definitions and lemmas extracted from Submission/Turn/Mode, Submission/Tilt/Model, Counts, Site and Means, with the original licenses and attribution in LICENSE and NOTICE. It compiles with Lean 4.33.1 and the Mathlib revision in lake-manifest.json. TwoSided.lean provides the same extension importing Submission.Tilt.Means directly. Compile these alternatives separately.

    lake exe cache get
    lake env lean -DautoImplicit=false Mini.lean
    lake build Submission.Tilt.Means
    lake env lean -DautoImplicit=false TwoSided.lean

The base project is the 248 ppm candidate described in README.md, built on Jerry Jiaheng Chen’s commit 7cb9469978e30d835ca02076ddf007a3d1bf984d. This additional lemma is independent of the numerical change to the candidate.

## Why this change stops at the source filter

PayLimit.lean proves a numerical obstruction for the fixed source width, top cost and unit cost in Phase/Bills.lean. The pay and safety hypotheses imply that drop can increase by at most 100 n, even if the overhead is free. Dividing by N gives at most 10^(-97) additional headroom. It follows that further work on this route needs to reduce the source cost or change the filter. This limitation applies only with these constants and hypotheses.

Run the additional check with Lean 4.33.1.

    lean PayLimit.lean
