# Missing-prime experiment: completed sampling results

No prime completion was found. This experiment evaluates exact missing denominators for sampled 125/125 core pairs, aiming at completed side sizes 125/126. It does not impose a numerical ceiling on the missing denominator and does not exhaust possible core sets.

## Main result

| Outcome | Distinct core pairs |
|---|---:|
| No positive completion possible (core product >=1) | 2,231,737 |
| Positive required r, but nonintegral | 1,770,025 |
| Integer r >=2 | 0 |
| Total distinct core pairs checked | 4,001,762 |

Every positive completion in this sample was fractional. None reached the fresh-prime test. Accordingly this is not a report of millions of primality tests or millions of tested huge primes.

## Largest calculated completion

The largest integer floor of a calculated r was 21,638,954,203,226. Its required value is strictly between that integer and 21,638,954,203,227, so it is about 21.6 trillion and is not an integer. The exact reduced fraction and its two cores are retained in guided_results.json (block 7, largest_floor_example). The independent validator recomputed this fraction from the separate reciprocal sums.

Large rational completions do not establish that a prime completion exists. Small numerical error after rounding would also not satisfy the exact equation.

## Phase counts

| Phase | Proposals | Duplicates rejected | Distinct exact core checks | Elapsed seconds |
|---|---:|---:|---:|---:|
| Native anchored random walk | 4,000,000 | 264 | 3,999,736 | 8.413 |
| Guided subset-sum selection | 2,027 | 1 | 2,026 | 14.617 |

The input unions of the two phases are disjoint as families, so their distinct exact core-pair counts can be added. Validation and smoke checks are not added as new experiments. The two phases overlapped in wall time, so elapsed times should not be read as a single exclusive CPU benchmark.

## What was independently checked

- All 1616 input unions are distinct, have 250 distinct prime values, and use only values from the stated pools.
- Native count totals agree with their per-configuration components.
- All 2026 recorded guided core pairs were independently reconstructed and checked using separate side products/numerators.
- Twenty-four saved large-value witnesses were independently checked with Fraction arithmetic.
- No integer completion >=2 occurred; no positive primality result was reported.

## Limits

These are finite, biased samples of cores. Anchors, bounded core pools, dependent random swaps and guided state selection all restrict coverage. The experiment rules out a missing prime for each tested core pair, but does not rule out huge-prime solutions with other cores. No statistical confidence level or global nonexistence conclusion follows from this sample.

See README.md for formulas, configurations, seeds, source files and reproduction commands. No search remains running.
