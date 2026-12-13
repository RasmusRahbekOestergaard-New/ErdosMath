# Erdős Problem 995

Erdős Problem 995 ([erdosproblems.com/995](https://www.erdosproblems.com/995)). Let
$n_1 < n_2 < \cdots$ be a lacunary sequence of integers and $f \in L^2([0,1])$. Estimate the
growth, for almost all $\alpha$, of

$$S_N(\alpha) = \sum_{1 \le k \le N} f(\{\alpha n_k\}).$$

For example, is it true that $S_N(\alpha) = o(N\sqrt{\log\log N})$ for almost all $\alpha$?

**Status (Dec 2026).** Solved, and the answer to the example question is **no**. Erdős (1949)
gave an example beating $N(\log\log N)^{1/2-\varepsilon}$ and an upper bound
$o(N(\log N)^{1/2+\varepsilon})$. Boon Suan Ho ([arXiv:2604.18535](https://arxiv.org/abs/2604.18535))
constructed a lacunary sequence and a mean-zero $f \in L^2$ beating $N(\log N)^{1/2-\varepsilon}$ for
every $\varepsilon > 0$, which settles the growth as $N(\log N)^{1/2+o(1)}$. The Lean proof below
sharpens this to the exact scale $N\sqrt{\log N}$ (see "What is proved"). The erdosproblems.com page
still lists the problem as open, pending review.

## Where this Lean proof comes from

**This folder is not our work.** It is a verbatim copy of
[saasom/Erdos995](https://github.com/saasom/Erdos995) by **Sigurd Høystad**, commit `7754f40`
(8 December 2026), released under the Apache License 2.0. It is the Lean proof registered in the
Palomar registry as `PALOMAR-2026-12-09-000007` and linked from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/995.lean).

We changed no Lean code. The only changes are:

- the upstream `README.md` was renamed to [`UPSTREAM_README.md`](UPSTREAM_README.md), and this file was added;
- the upstream `.github/` CI folder was left out.
- in `Challenge.lean` we added comments only: a NOTE explaining that its `sorry`s are
  intentional, and `-- intentional, see NOTE above` after each `sorry`. Its line in
  `verification/source-snapshot.sha256` was updated to match (upstream hash: `1bbe4b3aeff4…`).

[`LICENSE`](LICENSE), [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) and
[`CITATION.cff`](CITATION.cff) are kept as published.

## What is proved

All four theorems are in [`Erdos/Problem995/Final.lean`](Erdos/Problem995/Final.lean), in the
`Erdos995` namespace, and are re-exported by [`Solution.lean`](Solution.lean).

| Theorem | Statement |
|---|---|
| `erdos995_disproof` | `¬ Erdos995Statement`: the $o(N\sqrt{\log\log N})$ statement `erdos_995` of formal-conjectures is false. |
| `erdos995_sharp_upper` | For every sequence of positive integers and every real $f \in L^2([0,1])$, $S_N(\alpha) = o(N\sqrt{\log N})$ for almost every $\alpha$. |
| `erdos995_general_lower` | For every gauge $b_N = o(\sqrt{\log N})$ there are a lacunary $(n_k)$ and a mean-zero $f \in L^2$ with $\limsup S_N/(N\max(1,b_N)) = +\infty$ almost everywhere. |
| `erdos995_erdos_lower_bound` | Erdős's example: one pair $(n, f)$ with $\limsup S_N/(N(\log\log N)^{1/2-\varepsilon}) = +\infty$ a.e. for every $\varepsilon > 0$ (matches `erdos_995.variants.erdos_lower_bound`). |

So the worst-case growth is exactly the scale $N\sqrt{\log N}$: always $o(N\sqrt{\log N})$, and no
smaller gauge works for every lacunary sequence.

`Erdos995Statement` in [`Erdos/Problem995/Defs.lean`](Erdos/Problem995/Defs.lean) has the same
`partialSum`, `IsLacunary` and hypotheses as `erdos_995` in formal-conjectures (we compared the two
by hand; there is no Lean bridge yet, since this package does not import formal-conjectures).

The lower bound adapts Ho's repeated-spike construction directly on the circle; the upper bound
sums positive excesses over dyadic blocks. See the [paper](paper/erdos995.pdf) and the
[research note](notes/995/f1_erdos_995_lacunary.md) for a human-readable proof, and
[`UPSTREAM_README.md`](UPSTREAM_README.md) for the author's own account and literature notes
(Quas–Wierdl 2010 and Ho 2026).

## Build and check

```
cd Problem995
lake exe cache get
lake build
lake env lean Audit.lean   # prints the axioms of each public theorem
python3 scripts/check_axioms.py <audit output>
```

Lean `v4.35.0`, Mathlib `56a0058`. `Challenge.lean` contains `sorry` on purpose: it is the statement
file for the Palomar comparator, and every theorem in it is proved in `Solution.lean`. The upstream
[axiom audit](verification/axiom-audit.txt) shows that all four theorems depend only on `propext`,
`Classical.choice` and `Quot.sound`. All files in
[`verification/source-snapshot.sha256`](verification/source-snapshot.sha256) match their recorded
hashes. We have not rebuilt the package ourselves yet.
