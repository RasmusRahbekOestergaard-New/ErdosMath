# Row-specific probabilities and a two-part triangle proof

The schedule is 3,337,000 units of 10⁻¹⁵ below the 248 ppm baseline. Race.improves compares the exact rational exponent against the more recent 220 ppm Sprout result. The displayed change is 3 × 10⁻¹².

## Probability search

Start with the 220 ppm count laws. In each of five rounds, calculate a code length B[j] for each word whose total count is j. For a row of length k and count j, take the expectation d[j] of B[j+h] − B[0] over the unchanged source counts h for length 7−k. Convert the integer costs to bits by dividing by 10¹¹⁰. The new probability of row count j is proportional to

    binomial(k,j) × exp(−0.362 d[j]).

Normalize separately for k = 3, 4, 5 and 6. Round the resulting probabilities symmetrically on the 10⁻¹¹⁸ grid. Recompute the joint law by convolution and update the code lengths. The exponential function is used only in the search. Lean checks the resulting tables and their cost inequalities by integer arithmetic. The new laws slightly reduce both the row cost and the joint saving. The net effect depends on the price constraints.

## Geometry

The twelve outer cones enclose the rectangle [0.9132,1.3046] × [0.1025,0.1466]. In the upper left triangle let A, B and C denote the integer rays

    A = (9132,1363,10000)
    B = (10172,1466,10000)
    C = (9132,1466,10000).

The coefficient check on (A,B,C) fails at this schedule. Both (A,A+B,C) and (A+B,B,C) pass. When the coefficient of A is at least that of B, subtract the latter from the former and put it on A+B. In the other case reverse the roles. The Lean theorem cutCert combines the two cone proofs by this identity.

The strict inequality 1040 (10000 y − 1363) < 103 (10000 x − 9132) selects the remainder of the rectangle. The adaptive tree has 725 binary splits and 726 terminal rectangles. Of these, 162 are above the line and 564 use rational transfer estimates. See Submission/Chord/Adaptive.lean and Retune.lean. The split and the rational parameters are checked in Lean independently of the generator.

## Reproduction

Copy the search directory to an empty working directory. In that copy use Python 3.11+ with assertions enabled.

```sh
unzip baseline.zip
unzip baseline.zip -d duo
python3 duoGen.py
python3 duoTree.py
python3 duo/audit.py
python3 compare.py
python3 ablation.py
```

For search reproduction, provide the earlier 248 ppm baseline.zip separately. The archive is omitted here and is unnecessary for Lean verification. The generators write the revised Lean sources under duo. The README gives the verification commands. Logs, documentation and checksums are maintained separately.

Comparison.txt compares the two diagonals at the same schedule, with and without the new probability laws. The three booleans indicate success of the polynomial coefficient checks on the full triangle and the two halves. The 41 points on each diagonal are a numerical diagnostic. EndpointScan.csv tests individual upper endpoints for common bias values and exponential factors. Lower deltas are better. Neither the sampled points nor the endpoint tests certify the full running time. Only the selected schedule has been checked end to end here. No global optimum is asserted.

## Endpoint comparison

Among 601 common biases from 217 through 223 ppm and 61 exponential factors from 0.36170 through 0.36230, the best deltas at the old endpoint were −3334708 and −3334942 respectively. At the new endpoint they were −3338483 and −3338717. Moving the endpoint improved this diagnostic by 3775 grid units for each family. Switching to exponential probabilities improved it by 234 units at either endpoint. The actual proof uses −3337000 and the factor 0.362, with room for bounds on whole rectangles.
