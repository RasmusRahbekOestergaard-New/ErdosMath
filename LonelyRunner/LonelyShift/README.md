# Lonely Runner: moving off a rational grid

`LonelyShift.lean`, written by Rasmus Rahbek Østergaard with assistance from ChatGPT, proves a
**conditional criterion** for the integer-speed Lonely Runner problem. It does not prove a new case
of the conjecture. It says what a counterexample has to look like at a prime modulus q with
k < q ≤ 2k, and turns that into a concrete sufficient test for sixteen runners.
[`LonelyShift.pdf`](LonelyShift.pdf) is the two-page write-up (prepared with ChatGPT).

**Setting.** One runner is fixed at the origin; S is the set of the other runners' relative speeds,
positive integers, with |S| ≤ k − 1 (k runners in all). `Lonely k S` says some t > 0 has
‖vt‖ ≥ 1/k for every v ∈ S. The conjecture is that this always holds. It is known up to 13 runners:
8 by Rosenfeld (2025, arXiv:2509.14111), 9 and 10 by Trakulthongchai (2025, arXiv:2511.22427), and
11 to 13 by Sungkawichai and Trakulthongchai (2026, arXiv:2604.23906). Sixteen runners is open.

| Lean | Statement |
|---|---|
| `witness` | a rational time (akM + b)/(qkM) is lonely if every v·a mod q satisfies two explicit bounds |
| `coverage` | q ≤ 2k prime, q ∤ v for all v, not lonely ⇒ every signed class {b, −b} mod q contains a speed |
| `obstruction` | k < q ≤ 2k prime, M = max S alone in its class, not lonely ⇒ some v ≡ −2M (mod q) with (2k − q)M < (q − k)v |
| `endpoint_injective` | q = 2k − 1 prime, \|S\| ≤ k − 1, not lonely ⇒ each signed class mod q has exactly one speed |
| `endpoint` | q = 2k − 1 prime, \|S\| ≤ k − 1, not lonely ⇒ some v ≡ −2M (mod q) with (k − 1)v > M |
| `smallPrime` | k < q, 2q ≤ 3k prime, M alone in its class ⇒ lonely |
| `sixteen` | k = 16: if no speed is divisible by 31 and every v ≡ −2M (mod 31) has 15v ≤ M, then lonely |
| `pivot` | any speed u as pivot, any a, q not nec. prime: an explicit budget inequality implies lonely |
| `all_pivots` | at q = 2k − 1, a failing instance violates the budget for every pivot |
| `example_grid` | 15 speeds that hit all 15 classes mod 31 and defeat every pivot shift |
| `example_lonely` | the same 15 speeds are lonely for 16 runners (t = 3/20), so the grid method alone cannot finish |

**What it is worth.** `sixteen` settles only the sixteen-runner instances that meet its two
conditions; it does not settle sixteen runners. The last two theorems show that honestly: the pivot
test at q = 31 can fail on an instance that is in fact lonely. The proofs use times a/q with q prime
and residue classes of the speeds, as do the published proofs above (which use much larger primes
and computer search). We found no earlier statement of the signed-class coverage at k < q ≤ 2k or
of the −2M obstruction in those papers or in Barajas–Serra (seven runners, 2008), but the arguments
are short and a folklore version may exist. Priority has not been established.

The PDF mentions a Python program for an exact endpoint check on finite inputs; it was not part of
the upload and is not in this folder.

Every theorem uses only `propext`, `Classical.choice` and `Quot.sound`. Lean v4.33.1, Mathlib
`0df444a` (Prove2Me's default environment):

```sh
lake exe cache get && lake build
```

The results are also on Prove2Me, all proved, as the [`lonely-shift`](../../prove2me/lonely-shift) package
([`sixteen`](https://prove2.me/theorems/9cabfacb-a57d-51a8-85c1-a34b18fa8bd5),
[`endpoint`](https://prove2.me/theorems/dfefd441-26d5-5948-855d-538970fc99a3)).
