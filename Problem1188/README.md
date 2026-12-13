# Erdős Problem 1188: minimal distinct covering systems

Erdős Problem 1188 ([erdosproblems.com/1188](https://www.erdosproblems.com/1188)). A *distinct
covering system* is a finite set of congruences $a_i \pmod{n_i}$ with distinct moduli
$1 < n_1 < \dots < n_k$ such that every integer satisfies at least one of them. It is *minimal* if
no proper subset covers. Let $F(x)$ be the number of minimal distinct covering systems with every
modulus in $[1, x]$. Estimate $F(x)$.

**Status (Dec 2026).** Solved, though erdosproblems.com still lists it as open. Colin Snyder
posted a proof claim on 15 July 2026 (on the problem's
[proof-claims page](https://www.erdosproblems.com/forum/thread/1188/proof-claims)) that

$$F(x) = \exp\bigl(x^{1+o(1)}\bigr), \qquad\text{that is}\qquad \frac{\log\log F(x)}{\log x} \to 1,$$

with a Lean proof. formal-conjectures now marks
[`erdos_1188`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1188.lean)
as `research solved` and links the Lean proof by Will Blair in
[williamjblair/lean-proofs](https://github.com/williamjblair/lean-proofs/tree/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-1188).
Before this the best bounds were $\exp((\log x)^{3-o(1)}) \le F(x) \le \exp(O(x\log x))$, the lower
bound coming from Balister, Bollobás, Morris, Sahasrabudhe and Tiba. Erdős had guessed that $F(x)$
grows "very slowly". It does not: it is nearly doubly exponential.

This folder is an **exposition**: a copy of that Lean proof, checked here against the exact
formal-conjectures statement, a plain-language account of the construction, and exact values of
$F(x)$ for small $x$, which we computed ourselves.

## Where the Lean proof comes from

**The folder `Research/` is not our work.** It is a verbatim copy of
`starfleet/erdos-1188/` in [williamjblair/lean-proofs](https://github.com/williamjblair/lean-proofs)
at commit `4f915a3`, © 2026 Will Blair, released under the MIT License (kept in
[`LICENSE-MIT`](LICENSE-MIT)). `Research.lean`, `Audit.lean`, `lean-toolchain` and
`lake-manifest.json` come from the same place. We changed nothing in the Lean sources. The
upstream lakefile asked for Mathlib `git#stable`; ours pins the commit its manifest records,
`fabf563`, and adds our own library `Erdos1188`.

## What is proved

| Theorem | Statement |
|---|---|
| `Erdos1188.erdos_1188` (ours) | The formal-conjectures statement, word for word: `log (log F(x)) / log x → 1` |
| `Erdos1188.coveringCount_eq` (ours) | formal-conjectures' `coveringCount` equals the copied proof's `Research.coveringCount` |
| `Research.erdos1188_loglog_ratio_tendsto_one` | The same limit for the copied proof's own definitions |
| `Research.coveringCount_le_elementary` | $F(x) \le (x+2)^{x+1}$ for every $x$ |
| `Research.explicit_sparse_coarse_lower` | $F(x) \ge 2^{\lfloor x / (2048\,D\,(\lfloor\log_2(x+1)\rfloor+1)^4)\rfloor}$ once $x$ is large enough, for a fixed constant $D$ |

[`Erdos1188/Statement.lean`](Erdos1188/Statement.lean) copies the definitions and the statement
of formal-conjectures' `1188.lean` (Apache 2.0) without change, minus the `module` header and the
`category` attribute, which need the formal-conjectures library. The definitions in the copied
proof are the same term for term, so the bridge in
[`Erdos1188/Solution.lean`](Erdos1188/Solution.lean) is a few lines.

`lake build` succeeds with no `sorry`, and `lake env lean Audit.lean` prints:

```
'Research.erdos1188_loglog_ratio_tendsto_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1188.coveringCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1188.erdos_1188' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There is no `native_decide` and no custom axiom. We checked this ourselves on 13 December 2026
(Lean v4.31.0, Mathlib `fabf563`).

So, up to the logarithm, $\log F(x)$ lies between $x/(\log x)^4$ and $x\log x$. The polylogarithmic
gap is still open. The constant $D$ in the lower bound is the product of the first $2^{21}-1$
primes times $256^3\cdot2048\cdot2049$, so the lower bound only says something for astronomically
large $x$; it is an asymptotic result, not a numerical one.

## How the construction works

The upper bound is counting: a system picks, for each modulus $n \le x$, either no class or one of
$n$ residues, so $F(x) \le \prod_{n\le x}(n+1) \le (x+2)^{x+1}$.

The lower bound builds many minimal systems on the Chinese-remainder grid
$\mathbb{Z}/(Pq_0q_1\cdots q_{m-1}) \cong \mathbb{Z}/q_0 \times \dots \times \mathbb{Z}/q_{m-1} \times \mathbb{Z}/P$,
where $q_0 < q_1 < \dots$ are the first $m$ primes and $P$ is one more "closing" prime. A point of
the grid is a vector $(x_0, \dots, x_{m-1}; y)$.

1. **Frame classes.** For each coordinate $i$ and each nonzero value $a \in \mathbb{Z}/q_i$, take the
   set $\{x_i = a,\ x_j = 0 \text{ for } j \in F(i,a)\}$, where $F(i,a)$ is a set of *earlier*
   coordinates $j < i$. This set is one congruence class, modulo $q_i\prod_{j\in F(i,a)}q_j$.
   Every point that is not zero in all base coordinates lies in one of them: look at its last
   nonzero coordinate.
2. **Closing classes.** For each value $b \in \mathbb{Z}/P$, take
   $\{y = b,\ x_j = 0 \text{ for } j \in G(b)\}$, a class modulo $P\prod_{j\in G(b)}q_j$. These cover
   the points that are zero in every base coordinate. Using $P$ classes instead of one class
   modulo $q_0\cdots q_{m-1}$ keeps every modulus small.
3. **Distinct moduli.** For fixed $i$ the sets $F(i,a)$ are chosen distinct, and so are the sets
   $G(b)$; by unique factorisation all moduli are then distinct.
4. **Minimality.** Each class needs a point that no other class contains. The frame class $(i,a)$
   has the "spike" with $x_i = a$ and every other base coordinate zero, paired with a closing value
   $b$ whose set $G(b)$ is $\{i\}$, so the closing class misses it. The closing class $b$ has the
   point with all base coordinates zero and $y = b$. So the values of $P$ reserve the empty set and
   every singleton, and the remaining values get two-element sets.
5. **Counting.** For a late coordinate $i$, $F(i,a)$ is a "cross pair": one coordinate below a small
   threshold $h \approx 2048\log_2 i$ and one between $h$ and $i$. That keeps every modulus at most
   about (large prime)$^2$ times a small prime, and there are $h(i-h)$ cross pairs, more than twice
   the $q_i - 1$ values to which they are assigned. Different assignments give different systems,
   and the number of assignments is at least $2^{\binom{k}{2}}$ with
   $k \approx \sqrt{x/D}/(\log_2 x)^2$. Taking logarithms twice gives the lower bound
   $\log\log F(x) \ge (1-o(1))\log x$.

## Exact values for small x (our computation)

As far as we know no values of $F(x)$ itself had been published. (A comment on the problem page
counts the related irreducible covering *sets* of moduli.) We computed:

| $x$ | $F(x)$ |
|---|---|
| $2 \le x \le 11$ | 0 |
| $12 \le x \le 21$ | 24 |

All 24 systems for $x \le 21$ use the moduli $\{2,3,4,6,12\}$: they are the 12 translates of
$\{0 \bmod 2,\ 0 \bmod 3,\ 1 \bmod 4,\ 5 \bmod 6,\ 7 \bmod 12\}$ and the 12 translates of its
mirror image $a \mapsto -a$. So for $x \le 21$ no minimal system uses any other modulus, even
though moduli such as 5, 7, 9, 10, 14, 15, 18, 20 and 21 could in principle take part.

[`compute/count_minimal.c`](compute/count_minimal.c) and
[`compute/count_minimal2.c`](compute/count_minimal2.c) are two independent exhaustive searches
(a straight search over every modulus, and a search that branches on the least uncovered residue).
They agree wherever both were run ($x \le 19$), and a third brute-force check in Python gives 24
for $x = 12$. Both use one exact reduction: in a minimal covering system, if $p^e$ exactly divides a
modulus then $p^e$ divides some other modulus, so only moduli closed under this rule can occur and
the search runs modulo their least common multiple ($60$ for $x=12$, $1260$ for $18 \le x \le 21$).
These counts are computer checks, not Lean proofs.

```bash
gcc -O2 -o count_minimal2 compute/count_minimal2.c && ./count_minimal2 21   # about 3 minutes
```

From $x = 22$ the period jumps to $13860$ and the search gets much slower; $x = 24$, where the
first new irreducible moduli sets appear, would need a smarter method.

## Build

```bash
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4-master lake exe cache get
lake build
lake env lean Audit.lean
```

## Files

| File | Contents |
|---|---|
| `Erdos1188/Statement.lean` | The formal-conjectures definitions and statement (ours, copied from formal-conjectures) |
| `Erdos1188/Solution.lean` | Bridge: `coveringCount_eq` and `erdos_1188` (ours) |
| `Research/` | The Lean proof, copied from williamjblair/lean-proofs (MIT, Will Blair) |
| `Audit.lean` | `#print axioms` for the headline theorems |
| `compute/` | Exact counts of $F(x)$ for small $x$ (ours) |
