# A local choice of certificates for integer 3SUM

The proposed time exponent is

    7531388806440092185778196555765646833421 / 4140424313277722594926116369851841948924
    = 1.8189896099025534031474071491133305736802…

It is below 1.81898961 by approximately 9.74466 × 10⁻¹¹. The decimal is a display value. Race.bound and Race.belowTarget use rational numbers.

## Why changing the geometry helps

For fixed geometric prices and a fixed input split, the group, color and time constraints leave very little freedom. ScheduleLimit.lean documents this obstruction for an earlier split. The new argument makes the choice of geometric certificate *after* obtaining the three positive boundary coordinates x, y and z.

* Inside the rectangle 0.91 ≤ x/z ≤ 1.11 and 0.10 ≤ y/z ≤ 0.166, keep the old chord certificate. The side lengths S and R are at least 0.918, while T lies between 0.15 and 0.30. Four subintervals of T give bounds on the two mass ratios. A weighted Cauchy–Schwarz inequality transfers the old certificate to the new prices. See Submission/Chord/Retune.lean.
* Outside that rectangle, check the polynomial directly with the new prices at zero slack. The proof covers six sectors with two cones per sector. Each cone uses exact integer coefficient tests through Expand.cone_of. See Submission/Chord/LocalPrice.lean.
* Submission/Chord/Placed.lean expresses the choice as Selection. Each branch supplies sound prices, the applicable transfer, the side conditions and the required certificate at that particular boundary point.

In units of 10⁹², the coefficient v rises by 1.62 × 10⁻⁹ and K falls by 1.60 × 10⁻⁹ relative to the 248 ppm geometry. The label budget increases accordingly. The revised schedule lowers the time coefficient by 1.59 × 10⁻⁹ relative to the intermediate result in UPDATE.md. The row bias, site distributions and benchmark are unchanged. The stronger overlap result in TwoSided.md is independent.

## Provenance

This work extends the 248 ppm project at [CubeJerry/3sum-bound](https://github.com/CubeJerry/3sum-bound/tree/7cb9469978e30d835ca02076ddf007a3d1bf984d) by Jerry Jiaheng Chen, which builds on Luka Spinoti, Tao He and earlier projects. See NOTICE and Chen-README.md. UPDATE.md, PreviousSchedule.md, PROOF.md and UPSTREAM.md describe earlier stages with their own numerical targets.
