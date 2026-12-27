# Directed shortest paths at five edge densities (Jerry Jiaheng Chen's proof)

**Credit.** The algorithm, the Lean proof of correctness and cost, and the general density theorem are all
[Jerry Jiaheng Chen’s](https://github.com/CubeJerry/directed-sssp/tree/9485bd0c46bd960550907b6193b8364e22e7563a)
(`@CubeJerry`, with Google Antigravity), MIT licensed ([LICENSE](LICENSE)). The result itself is classical
(Dijkstra with a Fibonacci-type heap, O(m + n log n), Fredman and Tarjan 1987); what is new is the Lean proof, and
that is Chen's. Everything under `Submission/` is byte-for-byte his, and `Submission/Statement.lean` is the
Big O Speedrun verifier's `challenges/directed-sssp/VerifierStatement.lean`, byte for byte.

The only thing added here is five entry files that instantiate Chen's existing theorem
`HollowSSSP.polylog_density_bound b` at b = 2, …, 6, for the
[Big O Speedrun directed shortest paths board](https://bigospeedrun.com/directed-sssp) (Chen's own submission is
[verifier issue 412](https://github.com/bigospeedrun/verifier/issues/412), at b = 1).

| Entry file | Bound field | Best Lean Verified time on the board (27 Dec 2026) |
|---|---|---|
| rows/log2.lean | `n log^2 ; n log^2` | O(n log³ n) |
| rows/log3.lean | `n log^3 ; n log^3` | O(n log⁴ n) |
| rows/log4.lean | `n log^4 ; n log^4` | O(n log⁵ n) |
| rows/log5.lean | `n log^5 ; n log^5` | O(n log⁶ n) |
| rows/log6.lean | `n log^6 ; n log^6` | O(n log⁷ n) |

`Submission.lean` is a copy of `rows/log2.lean`.

## Why the bound holds

For each fixed b from 2 through 6, the cap is m ≤ n⌊log₂ n⌋ᵇ. Chen proves that the program solves every input in
the model with cost at most 400(n + m + k(⌊log₂(n+m+1)⌋ + 1)), where k ≤ n and k ≤ m + 1. Under this cap,
log(n+m+1) = O(log n), so the total is O(n logᵇ n), the classical bound at these densities. The same program keeps
the required polynomial fallback on denser graphs.

## Reproduce

With Lean v4.34.1 (elan), Lake, Git, curl and network access, run `./check.sh` in this folder. It fetches the two
pinned machine-model files `Frontier/Spec.lean` and `Frontier/CostModel.lean` from
[bigospeedrun/c-hd-proof](https://github.com/bigospeedrun/c-hd-proof) at `98c53acc` (they are not copied here),
gets the Mathlib cache (Mathlib `d13f23b`), builds `Submission` and checks each row in its own Lean process, since
all rows export the same name `Race.bound`. Our run is in [verification.txt](verification.txt): every row proves
`Race.bound` with only `propext`, `Classical.choice` and `Quot.sound`.
