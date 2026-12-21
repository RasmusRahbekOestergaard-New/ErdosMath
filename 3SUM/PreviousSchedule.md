# Tightening the 248 ppm schedule

This candidate builds on [Jerry Jiaheng Chen’s code](https://github.com/CubeJerry/3sum-bound/tree/7cb9469978e30d835ca02076ddf007a3d1bf984d) and preserves its tables, bias, rays, benchmark and algorithm. The change uses slack in the finite cost inequalities in Submission/Paint/Parameters.lean.

| Parameter | Change |
| --- | ---: |
| b | +4 × 10^88 |
| charge | −1.75 × 10^300 |
| time | −2 × 10^300 |
| trial | −2 × 10^399 |

Raising b spends some of the unused budget in the ho hypothesis of priced. It subtracts roughly 1.477 × 10^300 more from the exponent of gamma. Combined with the existing slack in the first and third tariff inequalities, this allows the stated charge reduction. The last two tariff inequalities then permit the lower time. The hm inequality limits further reductions with the other parameters fixed.

The compression condition is time × k ≤ position + trial with k = 10^99. The meter exponent M = position + trial decreases by 2 × 10^399. The compiler input is (8M + 2) / (8 × (10^410 − 1)), so the exact decrease before rounding is 2 × 10^399 / (10^410 − 1).

The new lower and upper fractions in Joint/Rounding.lean bracket this rate. Their cross determinant is one and their numerators sum to at least 10^40. Every intervening fraction therefore exceeds the numerator limit. Submission.lean uses the upper fraction and compares it to Chen’s bound.

CheckNumbers.lean checks the numerical conditions in isolation using Lean's kernel. It duplicates constants and does not import the full proof. The full build must still establish that the edited proof terms elaborate, that these are the required inequalities and that Race.bound has only the expected axioms.
