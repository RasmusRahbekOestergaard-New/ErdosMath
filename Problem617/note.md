# Erdős 617, r = 6: review of Sneiderman's hand proof (14 Dec 2026)

Source: github.com/Robby955/erdos-617-fixed-cases, r6/main.tex (18 July 2026, unrefereed, AI-assisted).
Claim: every 6-colouring of E(K37) has 7 vertices whose K7 misses a colour.

## Status of 617 (checked 14 Dec 2026)
- r = 3, 4: Erdős–Gyárfás 1999 (r = 3 already Chung–Liu 1978). Our own SAT runs confirm r = 3 (K10 unsat) and find a K16 colouring for r = 4; plain SAT on K17 for r = 4 does not finish in 10 min.
- r = 5: Xia–Szeider, arXiv 2610.24484 (Oct 2026): Lean reduction + drat-trim-checked SAT. Also Sneiderman hand proof (July).
- r = 6..9: Sneiderman (July 2026, unrefereed); r = 7–9 computer-assisted. Also r = 12, 18 claimed; r ≥ 139,900 claimed with Lean (Dec 2026, Röhrig had 200,000).
- erdosproblems.com still lists 617 as open.

## Structure of the r = 6 proof
Colour graph G is "admissible": every 7-set spans ≤ 16 edges; α(G) ≤ 6.
- P3: admissible, 18 vertices, α ≤ 3, e ≤ 55 ⇒ K6.
- Q19: admissible, 19 vertices, α ≤ 3, e ≤ 66 ⇒ K6.
- H25: 25 vertices, α ≤ 4, e ≤ 81 ⇒ K6.  P4: 24 vertices, α ≤ 4, e ≤ 70 ⇒ K6.
- T31: 31 vertices, α ≤ 5 ⇒ e ≥ 97 (peel three K6's, end at a triangle-free 13-vertex complement, Lemma "terminal").
- Main: least colour has ≤ 111 edges; Brooks gives δ ≤ 5; averaging down to 31 vertices contradicts T31.

## Review result
Read every step. All case analyses check out, and all averaging tables were recomputed exactly (Python Fractions): they match.
- Lemma 2.3 (18-vertex endpoint, using the Kang–Pikhurko equality characterisation) is not needed: in P3 with d = 5, exact accounting already gives e(R) = 51 + a + k ≥ 51, and the d ≤ 4 and d = 6 cases don't use it. So the only external inputs are Brouwer's bound (triangle-free non-bipartite graph on 11 vertices has ≤ 26 edges) and Brooks's theorem.
- No gap found. Small presentational point: P3 states "Otherwise Lemma 2.3 gives e(R) ≥ 51", which is harmless but redundant.

## Suggested next step
The proof is elementary finite combinatorics, so it's a good Lean target (fixed sizes, Finset/SimpleGraph). Brouwer's n = 11 bound and Brooks (only the 6-regular, 37-vertex case) are the heaviest pieces.
