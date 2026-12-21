# Rescaling the input split

The starting point is the 248 ppm proof by Jerry Jiaheng Chen at CubeJerry/3sum-bound commit 7cb9469978e30d835ca02076ddf007a3d1bf984d and the intermediate schedule in PreviousSchedule.md.

## What the overlap experiment taught us

PayLimit.lean bounds the improvement available at fixed top cost. ScheduleLimit.lean goes further. It drops all source and pair cost assumptions. It retains the group, color and time inequalities and compression, with the original split and geometric prices. Even allowing a variable scale, the resulting rational compiler target with numerator below 10^40 cannot beat the previous schedule's upper fraction. This follows by eliminating the scale and color parameters and checking a pair of adjacent fractions. This obstruction is specific to those parameters and that compiler formula. It places no general lower bound on 3SUM.

## The new candidate

Increase block, scale, g and lock by the factor 1 + 2 × 10^(-11). Decrease u to keep g + u constant and set position to u × k. The larger block increases the tag and shift capacities. Round tagG and shiftG down using the upper log coefficient. Take the largest admissible s from the lower tag bound. Choose tint subject to both the row capacity and geometric color price. Set time by rounding up the hm lower bound. Choose b as large as the ho inequality permits and set charge to u + tint + time − 2. CheckNumbers.lean checks the resulting constants independently.

The construction keeps the original row and source distributions. It does not require the stronger mask inequality. The new meter is position + trial. Its compiler rate is (8 × meter + 2) / (8 × (10^410 − 1)). The difference from the previous candidate is about 3.62021 × 10^(-12). The comparison in Race.improves and audit.py uses Chen’s fraction. The rebalance theorem compares directly with the intermediate schedule.

The modified project entry point and the underlying proof have yet to be verified together. A passed arithmetic check cannot rule out elaboration errors elsewhere in the proof.
