# Stage 9 — Testing 0.5005 and 0.5001

**Both unrestricted levels remain open in this project.** The new files give an
exact exceptional-modulus criterion, a necessary consequence of failure, and a
sufficient fourth-moment estimate with an explicit gap. No claim of novelty is made.

## What was tested

All statements here use integer $x>2$, $L=\log x$ and the original prime-counting error

$$
E(x,q)=\max_{(a,q)=1}\left|\pi(x;q,a)-\frac{\pi(x)}{\varphi(q)}\right|.
$$

The maximum includes every reduced residue. Stage 8 used the ψ formulation.
The existing partial summation bridge can lose a little in the level, so the new
argument works directly with π. The working cutoff is $\sigma=0.49999$.
Bombieri–Vinogradov covers all moduli up to $x^\sigma$. This is an application of
the existing theorem below 1/2, not a new unconditional level.

## The exact test

For each $A>0$, put

$$
S_A(x)=\{x^\sigma<q\le x^\theta:\ \varphi(q) E(x,q)>x/L^{A+2}\}.
$$

These are exceptional **moduli**, distinct from the exceptional residues of Stage 8.
Outside this set, the contribution within the window is at most $8x/L^A$.
Inside, the elementary bound $\varphi(q) E(x,q)\le4x$ controls the cost per modulus.

[ExceptionalModuli.lean](ElliottHalberstam/ExceptionalModuli.lean) proves that
EH at θ is equivalent to the following condition for every $A>0$ with a constant
independent of x.

$$
\sum_{q\in S_A(x)}\frac{1}{\varphi(q)}\le\frac{C_A}{L^A}.
$$

The reverse implication uses the elementary bound above. For necessity, apply
EH with exponent $2A+2$ on the exceptional set and use the defining strict inequality.

**What failure would require.** The theorem `many_exceptional_of_not_ehLevel`
shows that if the level fails, then for some fixed $A>0$ and every $K>0$
there are arbitrarily large integers x with

$$
|S_A(x)|>K\,x^\sigma/L^{A+1}.
$$

The lower bound concerns a sequence of x, not every x. It leaves room for a
vanishing fraction of moduli to be exceptional. Ruling out such clusters
would suffice. The proof does not rule them out.

## The fourth-moment attempt

Write $M_A(x)=\sum_{q\in S_A(x)} E(x,q)^4$. Two applications of Cauchy–Schwarz give

$$
\left(\sum_{q\in S_A(x)} E(x,q)\right)^4
\le |S_A(x)|^3 M_A(x)\le x^{3\theta}M_A(x).
$$

[PrimeFourthMoment.lean](ElliottHalberstam/PrimeFourthMoment.lean) proves sufficiency
of $M_A(x)\le C_A x^{4-3\theta}/L^{4A}$ for each $A>0$.
A strict power improvement allows any fixed logarithmic loss.
This fourth-moment condition is sufficient. Its necessity has not been shown.

| Target θ | Critical exponent 4 − 3θ | Example sufficient exponent with log loss | Proved baseline exponent |
|---|---:|---:|---:|
| 0.5005 | 2.4985 | 2.4984 | 2.50003 |
| 0.5001 | 2.4997 | 2.4996 | 2.50003 |

[Level05005.lean](ElliottHalberstam/Level05005.lean) gives the unconditional baseline
$M_A(x)\le 55296 L^5 x^{4-3\sigma}$. This follows by bounding three powers
pointwise and summing the fourth. The exponent gap is 0.00153 for the first target
and 0.00033 for the second. These differences measure the estimates, not the
difficulty of proving the improvement. The baseline could meet the strict power
test only if $\theta<\sigma$. Moving σ closer to 1/2 from below cannot close this gap.

The audit checks the two sufficient exponents as **implications**. It checks the
baseline unconditionally. No finite range of numerical examples can verify the
missing uniform bound.

## Reproduce

Run from the folder containing the pinned toolchain and Lake manifest.

```sh
lake exe cache get
lake build
lake env lean Stage9Audit.lean
```

[Audit source](Stage9Audit.lean) · [Verification output](Stage9-Verification.txt)
