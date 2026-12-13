# Stage 8 — Character correlations and the worst residue

The new results concern the ψ formulation. They control a root mean square and a
maximum over a restricted set of residues. The maximum over **all** reduced
residues remains open above level one half. No claim of novelty is made.

## What holds without hypotheses on primes

Write $L=\log x$ and $e(q,a)=\psi(x;q,a)-\psi(x)/\varphi(q)$. The average below
runs over the reduced residues modulo q.

$$
R(q)=\left(\frac{1}{\varphi(q)}
\sum_{a\in(\mathbb Z/q\mathbb Z)^\times}|e(q,a)|^2\right)^{1/2}.
$$

For every fixed $\theta<1$ and $A>0$, `residueRMS_saving` gives

$$
\sum_{1\le q\le x^\theta} R(q)\le C_{\theta,A}\frac{x}{L^A}\qquad (x>2).
$$

For any fixed $B\ge 0$, remove those a for which $|e(q,a)|>L^B R(q)$.
At most $\varphi(q)/L^{2B}$ residues are removed at each q
(`exceptionalResidues_card`). The maximum error over the remaining classes,
defined as zero if none remain, satisfies the same type of estimate with
a constant depending also on B (`trimmedError_saving`).

For example, the audit checks $\theta=0.9$, $A=5$, $B=3$. The fraction removed is
at most $1/L^6$ per modulus. The exceptional set can change with x and q and
can include the very worst class. A small fraction alone gives no uniform
bound on that class. For small x the fraction bound can be vacuous.

## Where the savings come from

Let S be the nonprincipal characters modulo q with conductor above D. For
$z_\chi(a)=\overline{\chi(a)}\,\psi(x,\chi^*)$ define

$$
H(q)=\sum_{\chi\in S}|\psi(x,\chi^*)|^2,\qquad
T(q,a)=\operatorname{Re}\sum_{\chi\in S}\sum_{\xi\in S,\,\xi\ne\chi}
z_\chi(a)\overline{z_\xi(a)}.
$$

Here χ* denotes the primitive inducer. The squared wave is exactly H + T.
Averaging over the units gives H by orthogonality. Pairing different
characters can still make T large at a particular residue.

* [CharacterDiagonal.lean](ElliottHalberstam/CharacterDiagonal.lean) applies
  the character large sieve to Λ on dyadic blocks of primitive moduli.
  Grouping induced characters by conductor and using Cauchy–Schwarz gives
  the finite estimate below for $Q\le x$, $x>2$ and $D\ge0$.

$$
\left(\sum_{q\le Q}\frac{\sqrt{H(q)}}{\varphi(q)}\right)^2
\le 192x L^7\left(\frac{8x}{\max(1,D)}+20Q\right).
$$

Taking $D=\lfloor L^{2A+7}\rfloor$ and $Q=\lfloor x^\theta\rfloor$
saves any prescribed log power A after taking square roots. The second term
uses $\theta<1$.

* [ResidueMeanSquare.lean](ElliottHalberstam/ResidueMeanSquare.lean)
  proves Parseval, then restores the small conductors and induction errors
  using the earlier uniform estimates. The final RMS concerns the original ψ.
* [CharacterOffDiagonal.lean](ElliottHalberstam/CharacterOffDiagonal.lean)
  proves an equivalent target involving only distinct characters.

## Exactly what remains

Fix $\sigma<1/2$, for example 0.49. For each $1/2<\theta<1$ and $A>0$, use
the cutoff D above. The missing estimate is

$$
\sum_{x^\sigma<q\le x^\theta}
\max_{a\in(\mathbb Z/q\mathbb Z)^\times}
\frac{\sqrt{\max(0,T(q,a))}}{\varphi(q)}
\le C_{\sigma,\theta,A}\frac{x}{L^A}.
$$

The square root is taken **after** the signed pair sum. The two directions
of `elliottHalberstamConjecture_iff_offDiagonalTail` show that this family of
estimates is equivalent to the full conjecture. The equivalence at level
0.5001 in the audit concerns ψ and leaves this estimate as the hypothesis.
A proof at a single level would still leave the higher levels to establish.

## Reproduce

From the project directory with its pinned Lean toolchain and Mathlib revision, run

```sh
lake exe cache get
lake build
lake env lean Stage8Audit.lean
```

The audit checks every new theorem's axioms and four example statements.
