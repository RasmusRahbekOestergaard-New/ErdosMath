# Completed 125/126 search batch

No solution found. This is a bounded exact computational result, not a solution of unrestricted Erdős problem 307 or the unrestricted 125/126 case. No further search is left running.

| Every prime at most | Pool size | Omitted primes | Qualifying combined supports checked | Complete? | Solutions |
|---:|---:|---:|---:|:---:|---:|
| 1607 | 253 | 2 | 31,372 | Yes | 0 |
| 1609 | 254 | 3 | 2,634,696 | Yes | 0 |
| 1613 | 255 | 4 | 166,586,213 | Yes | 0 |

The ranges overlap; the final row includes the smaller ranges. Counts refer to combined prime sets with reciprocal sum >2. The square tests reject all partitions of each such support at once, so these are not counts of individually enumerated 125/126 partitions.

## Final scope

For prime ceiling 1613 there are 255 available primes. Exactly 251 are selected, so 4 are omitted. The theoretical support count is 172,061,505. Exact mass pruning rejects 5,475,292, leaving 166,586,213 qualifying supports. Every one fails the necessary square tests. This excludes every 125/126 pair using primes <=1613.

## Performance and validation

The first omission version completed the final scope in 8.892679 traversal seconds. The optimized version completed it in 2.985009 seconds while another validation process was also running. These are measurements from this environment, not a universal speed claim.

The optimization was checked against the completed counts and traversal statistics. The new omission method was independently compared with the previous included-prime engine on the smaller completed scopes. See the saved crosscheck records and README.md.

## Research assessment

These checks validate a practical exact enumerator and extend our own bounded coverage. They have not produced a new general obstruction or a credible route to resolving #307. The recommendation at this checkpoint is to pause the problem rather than interpret larger counts as evidence that a breakthrough is near. The source and data are preserved if a specific new lemma or better-targeted search later gives a reason to return.
