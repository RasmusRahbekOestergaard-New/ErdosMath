# Small n: upper bounds on F(n) from explicit graphs that are not good

Each row is a connected graph G on n vertices (graph6 in `results.json`) together with a blow-up
H of C₅ on 2n − 1 vertices (part sizes in cyclic order, part i joined completely to parts i ± 1)
such that G does not embed in the complement of H. H is triangle-free, so G is not good and
F(n) ≤ e(G) − 1 (Lean: `not_good_of_host`, `F_lt_of_not_good`).

| n | e(G) | parts of H | F(n) ≤ | previous best claim | source of G |
|---|---|---|---|---|---|
| 13 | 25 | 5,5,5,5,5 | 24 | 24 [Kat] (Brandt: 25) | Kataria |
| 14 | 30 | 5,5,5,6,6 | 29 | 29 [Kat] | Kataria |
| 15 | 34 | 5,6,6,6,6 | 33 | 33 [Kat] | Kataria |
| 16 | 40 | 5,6,6,7,7 | 39 | 39 [Kat] | Kataria |
| 17 | 43 | 7,6,7,7,6 | **42** | 43 [Kat] | this folder |
| 18 | 41 | 7,7,7,7,7 | **40** | 44 [Kat] | this folder |
| 19 | 49 | 7,7,7,8,8 | **48** | 54 [Kat] | this folder |
| 20 | 51 | 8,8,8,8,7 | **50** | 53 [Kat] | this folder |
| 21 | 57 | 8,8,9,8,8 | 56 | none | this folder |
| 22 | 60 | 9,8,9,9,8 | 59 | none | this folder |
| 23 | 59 | 9,9,9,9,9 | 58 | none | this folder |
| 24 | 66 | 10,10,9,9,9 | 65 | none | this folder |

For n ≤ 12 the exact values are known [BBH98]: F(n) = 1, 2, 5, 7, 8, 11, 11, 16, 18, 23, 23 for
n = 2, …, 12. [Kat] is P. Kataria, [Sovi11/erdos-1182](https://github.com/Sovi11/erdos-1182)
(unrefereed); his part sizes are listed in pentagram order and were converted.

The bounds are not monotone in n (F(23) ≤ 58 < 59), which only shows that the search is far from
optimal at some n. They do not contradict Brandt's expectation F(n) > 2n for large n: every bound in
the table is at least 2n + 1 except at n = 13 (F(13) ≤ 24 < 26), and F(12) = 23 < 24 is exact.

## How the new graphs were found

`search.py`: start from a random d-regular graph that does not embed (one SAT call per test, on
the five parts with cardinality constraints), delete edges greedily while the graph stays
connected and does not embed, then do 60 random edge swaps, each followed by greedy deletion.
`driver.py` runs this in parallel. The same search with other triangle-free cores (Andrásfai
graphs on 8 and 11 vertices, C₁₃(1,5), Petersen, Clebsch, Grötzsch) gave much denser graphs at
n = 13 (39 edges or more), so only C₅ blow-ups were used beyond that.

## Independent checks

Two checks, both independent of the SAT encoding used in the search:

* `check_dfs.py results.json` (16 seconds): plain exhaustive backtracking, no SAT solver, over
  all maps φ : V(G) → ℤ/5 with at most `parts[i]` vertices in part i such that every edge of G
  goes inside a part or between two parts at distance 2 on C₅. It also checks that G is connected,
  has the stated number of edges, and that the parts sum to 2n − 1. Every row: no map exists.
  As a sanity check, for every row and every edge of G, deleting that edge produces a graph for
  which the backtracking does find a map (verified against the SAT encoding, and each map found
  was checked edge by edge), except one edge at n = 13; so the graphs are edge-minimal for their
  host.
* `verify.py results.json` builds H explicitly on 2n − 1 vertices, checks that it is
  triangle-free, and asks a SAT solver (Glucose 4 by default, `--cadical` for CaDiCaL) for an
  injective map V(G) → V(H) sending edges to non-edges. It is UNSAT for every n ≤ 17 within a few
  minutes; for n ≥ 18 the explicit encoding is too slow for these solvers (see
  `verify_cadical.log`), so for those rows the backtracking check is the independent one.

Both checks also confirm all eight of Kataria's certificates for n = 13, …, 20
(`kataria_certificates.json`, converted to cyclic part order; `verify.py` with Glucose takes
about 7 minutes for those).

## Reproduce

```bash
pip install python-sat networkx
python3 check_dfs.py results.json       # 16 s, exhaustive, no SAT
python3 verify.py results.json --n=17   # explicit host, SAT
python3 driver.py 17,18,19,20 C5 8 23   # the search (random; results vary with the seed)
```
