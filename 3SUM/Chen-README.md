# Deterministic integer 3SUM in O(n^1.8189896115161736…)

**Jerry Jiaheng Chen (`@CubeJerry`) with Google Antigravity**, author of the `1.818989611516…` improvement.

This work extends [Luka Spinoti's proof at `ed5aa45`](https://github.com/LSpinoti/3sum-bound/tree/ed5aa45c3e3636a1e04d7ddba72863fae1351e86) (with OpenAI Codex), which extends [Tao He's proof at `1fb7e2d`](https://github.com/HtBest/3sum-bound/tree/1fb7e2da07506d887db997e453af2853ae2c047e), and strictly improves upon Rasmus Østergaard's live Rank-1 bound (`90949480617/50000000000 = 1.81898961234`, verifier issue #408).
[Submission.lean](Submission.lean) gives the word-RAM theorem and an exact kernel-checked comparison with `90949480617/50000000000`.

The bound is the reduced fraction:

```text
3909511745566551144136382736140894016979/2149276565855631650596795212766415898963
= 1.8189896115161736109174836768949809001423…
```

It is the least rational above the exact word-RAM rate whose numerator has at most 40 decimal digits. [Rounding.lean](Submission/Joint/Rounding.lean) proves both strictness and 40-digit Farey optimality.

| Result | Time exponent |
| --- | ---: |
| Tao He (`1fb7e2d`, #390) | 1.818989654436173610917… |
| Luka Spinoti (`ed5aa45`, #393) | 1.818989613926173610917… |
| Rasmus Østergaard (#408) | 1.818989612340000000000… |
| **This proof (248 ppm bias + 17 tangent COP rays)** | **1.818989611516173610917…** |
| Decrease vs. Rasmus Østergaard | `8.238264e-10` |
| Decrease vs. Luka Spinoti | `2.410000e-9` |
| Decrease vs. Tao He | `4.292000e-8` |

```lean
theorem Race.bound : EndStatement.ThreeSum.SolvedInTime ((3909511745566551144136382736140894016979 : Rat) / 2149276565855631650596795212766415898963) :=
  Boost.Paint.paid Boost.Curve.placed
```

For each fixed input magnitude exponent, a deterministic word-RAM program
decides whether three distinct input positions sum to zero. It works for
every sufficiently large word width in the sense of the
[original benchmark](https://github.com/anthropics/formal-math/blob/e1a4e6508154ea59f030480661590a9fe3018011/3sum-apsp/EndStatement.lean).
The improvement concerns the asymptotic exponent. The proof gives no
practical crossover estimate.

## What changed

Building on Spinoti's two-sided bias transfer (`Reprice` in `Submission/Chord/Placed.lean`) with zero changes to Tao He's inherited chord subdivisions or polynomial certificates (`Submission/Chord/Rings.lean`, `Submission/Chord/Expand.lean`, `Submission/Chord/Dimension.lean`, `Submission/Chord/Coupon.lean`):

1. **Optimal symmetric row-word bias (`theta = 31/125000 = 248 ppm`)**: updates the row-word and combined pair-count tables ([Lefttable.lean](Submission/Phase/Lefttable.lean), [Pairtable.lean](Submission/Phase/Pairtable.lean), [Bills.lean](Submission/Phase/Bills.lean)), certifying a row capacity loss of `90.72e-9` (`90.703786e-9` exact) and a joint pair saving of `708.499385e-9` (`+280.79e-9` above Tao He's uniform row law).
2. **Tangent-ray geometric transfer ([Retune.lean](Submission/Chord/Retune.lean))**: replaces the 4 coarse COP inequalities and `10^-5` tightness cutoff with 17 exact tangent COP rays `(p, q, w) = (y+z, x+z, x+y)` along the active boundary arc, a `10^-6` tightness cutoff (`t + 1/1000000 <= T`), and a 32-step `Room` staircase, lowering the geometric exponent `K` by `133.66e-9`.
3. **Re-balanced color prefix & subgroup interpolation ([Parameters.lean](Submission/Paint/Parameters.lean), [Price.lean](Submission/Paint/Price.lean), [Final.lean](Submission/Joint/Final.lean))**: re-balances the subgroup parameter `b` upward (`dwb = dK`) so `d(alpha)/dK = +1` while maintaining full slack on all tariff and capacity inequalities, and updates the word-RAM schedule and 40-digit Farey rounding ([Rounding.lean](Submission/Joint/Rounding.lean)).

## Verification

The repository pins Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.
Run from this directory with Elan installed.

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build Submission
lake env lean Submission.lean
```

The entry point prints the axioms of `Race.bound`, `Race.improves`, `Race.sharp` and `Boost.Joint.Rounding.optimal`.
The expected list is `[propext, Classical.choice, Quot.sound]`.
The SHA-256 of [the local benchmark](Submission/EndStatement.lean) is
`4291e3f05781cea42f9d672ff73ceac1f6d1a0c3021038e94372fa8f7e1ad987`.

An optional `python3 audit.py` run with Python 3.11 or newer reproduces the
new tables and compares the final rational exponents. The Lean proof
checks the integer literals directly and is independent of Python.

## Credit

- **Jerry Jiaheng Chen (`@CubeJerry`) with Google Antigravity**: `1.818989611516…` improvement (248 ppm row bias, 17 tangent COP rays, 32-step `Retune` staircase, re-balanced parameters, and 40-digit Farey rounding).
- **[Luka Spinoti](https://github.com/LSpinoti)** (with OpenAI Codex): two-sided bias architecture, `Reprice` geometric transfer, `Expand.lean`, and `1.818989613926…` bound (`LSpinoti/3sum-bound@ed5aa45`).
- **[Tao He](https://tao-he.com)**: underlying deterministic integer 3SUM construction, geometric certificate, and Lean proof (`HtBest/3sum-bound@1fb7e2d`), building on Yilin Liu's site and variance methods.
- **Max Petersen (`@mvp593`)** and predecessors: earlier Lean word-RAM proof framework (`mvp593/math`).
- **OpenAI**: `openai/math` geometric and matrix multiplication bounds (`Submission/OAI`, Apache-2.0).
- **Anthropic**: formal benchmark statement (`Submission/EndStatement.lean`), based on work by Josh Alman and Virginia Vassilevska Williams.

The [upstream README](UPSTREAM.md#source-credit) and [Luka Spinoti's proof note](PROOF.md) are preserved in full. See [NOTICE](NOTICE) for the full modification history and [LICENSE](LICENSE) for the Apache 2.0 license.
