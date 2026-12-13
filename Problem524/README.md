# Erdős Problem 524

Erdős Problem 524 ([erdosproblems.com/524](https://www.erdosproblems.com/524)). For $t \in (0,1)$
write $t = \sum_{k \ge 1} \epsilon_k(t) 2^{-k}$ and let

$$M_n(t) = \max_{x \in [-1,1]} \Big| \sum_{1 \le k \le n} (-1)^{\epsilon_k(t)} x^k \Big|.$$

What is the correct order of magnitude of $M_n(t)$ for almost all $t$?

**Status (Dec 2026).** Solved. Salem and Zygmund (1954) proved the upper envelope
$\limsup_n M_n(t)/\sqrt{2n\log\log n} = 1$ a.e., and Letwin and Sawhney
([arXiv:2604.19294](https://arxiv.org/abs/2604.19294)) proved the sharp lower envelope
$\liminf_n \log(M_n(t)/\sqrt n)/(\log\log n)^{1/3} = -(3\pi^2/4)^{1/3}$ a.e.

## Where this Lean proof comes from

**This folder is not our work.** It is a verbatim copy of
[saasom/Erdos524](https://github.com/saasom/Erdos524) by **Sigurd Høystad**, commit `e8cc36f`
(8 December 2026), released under the Apache License 2.0. It is the Lean proof registered in the
Palomar registry as `PALOMAR-2026-12-09-000027` and linked from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/524.lean).

We changed no Lean code. The only changes are:

- the upstream `README.md` was renamed to [`UPSTREAM_README.md`](UPSTREAM_README.md), and this file was added;
- the upstream `.github/` CI folder was left out.
- in `Challenge.lean` we added comments only: a NOTE explaining that its `sorry`s are
  intentional, and `-- intentional, see NOTE above` after each `sorry`. Its line in
  `verification/source-snapshot.sha256` was updated to match (upstream hash: `8e59e31670e1…`).

[`LICENSE`](LICENSE), [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) and
[`CITATION.cff`](CITATION.cff) are kept as published. The modules under `Erdos/Problem520/`,
`Erdos/Problem1144/` and `Erdos/Shared/` are probability tools from the same author's
[Erdos520](https://github.com/saasom/Erdos520) and [Erdos1144](https://github.com/saasom/Erdos1144)
repositories, which the 524 proof imports.

## What is proved

The headline theorem is `Erdos.Problem524.erdos524_exactConstant` in
[`Erdos/Problem524/Final.lean`](Erdos/Problem524/Final.lean): there is a deterministic $K > 0$ such
that for almost every $t \in (0,1)$

$$\limsup_n \frac{M_n(t)}{\sqrt{2n\log\log n}} = 1
\quad\text{and}\quad
\liminf_n \frac{M_n(t)}{\sqrt n\,\exp\big(-(3\pi^2/4)^{1/3}(\log\log n)^{1/3}\big)} = K.$$

This matches `erdos_524` in formal-conjectures; the definitions are written slightly differently (for example `elementaryLowerScale` is defined through `envelopeThreshold`), and we have not yet proved a Lean bridge between the two statements. `Erdos.Problem524.erdos524`
gives the Letwin–Sawhney logarithmic form. [`Challenge.lean`](Challenge.lean) holds the statements
with `sorry` (for the Palomar comparator), and [`Solution.lean`](Solution.lean) re-exports the
proofs. See [`UPSTREAM_README.md`](UPSTREAM_README.md) for the full list of theorems and the
[paper](paper/erdos524_theta1.pdf) for a human-readable proof.

## Build and check

```
cd Problem524
lake exe cache get
lake build
lake env lean Audit.lean   # prints the axioms of each public theorem
```

Lean `v4.35.0`, Mathlib `56a0058`. `Challenge.lean` contains `sorry` on purpose: it is the statement
file, and every theorem in it is proved in `Solution.lean`. The one `axiom` in the folder,
`completeOneSidedHarperBlock` in `Erdos/Problem1144/HarperBlock.lean`, belongs to Problem 1144 and is
not used by any 524 theorem; the axiom audit confirms that every 524 endpoint depends only on
`propext`, `Classical.choice` and `Quot.sound`.
