# How the two-sided bias lowers the exponent

**[Luka Spinoti](https://github.com/LSpinoti)**, lead author of the 1.818989614 improvement.
OpenAI Codex generated the argument, exposition, Lean changes and checks.

The reference point throughout is [Tao He, commit 1fb7e2d](https://github.com/HtBest/3sum-bound/tree/1fb7e2da07506d887db997e453af2853ae2c047e).
This note explains the differences from that proof. The exact statement and
proof are in [Submission.lean](Submission.lean) and its imports.

## 1. A second count law

The construction has seven positions at a site, with $b$ source positions
and $k=7-b$ row positions. The four values $b=1,2,3,4$ have normalized
multiplicities $w_b$ from [Bills.total](Submission/Phase/Bills.lean), namely
the integer coefficients divided by $10^{99}$. The original source law
$Y_b$ is unchanged. Replace the uniform row word by a word $x$ of
probability

$$
p_k(x)=2^{-k}\left(1+\frac{13}{50000}\,
\frac{(2|x|-k)^2-k}{2}\right),
$$

where $|x|$ counts ones. This is positive and normalized because a uniform
word has $\mathbb{E}(2|x|-k)^2=k$. The law is symmetric under bit
complementation. It slightly favors counts further from the mean.
The individual bits are still fair.

Why perturb a uniform law? Its first derivative of entropy along any
mass-preserving direction vanishes. The combined count already has a
nonuniform word law because of the source bias. Its entropy can decrease
to first order. The finite inequalities below certify the effect at the
chosen perturbation without using a Taylor approximation.

Let $X_k$ denote the count distribution $\binom{k}{j}p_k(x)$ for $|x|=j$.
The source count distribution $Y_b$ is obtained from its per-word
probabilities in the same way. Form the mixture

$$
Q(j)=\frac{\sum_b w_b (X_{7-b}*Y_b)(j)}{\sum_b w_b}.
$$

The pair code assigns a word of weight $j$ the probability
$\widehat Q(j)/\binom{7}{j}$, with $\widehat Q$ rounded on the
$10^{-118}$ grid and normalized. The total count is invariant under the
permutations used in [Phase.Invariant](Submission/Phase/Invariant.lean).
Consequently the existing orbit restriction can use this code with no
change to its invariance proof.

The [row](Submission/Phase/Lefttable.lean) and
[pair](Submission/Phase/Pairtable.lean) tables use the integer ceiling of
$-10^{110}\log_2 p$ for each word. Each also supplies costs for counts.
[Phase.Check](Submission/Phase/Check.lean) checks their inequalities by
integer arithmetic. In normalized units the results are

| Quantity | Approximate value | Amount used |
| --- | ---: | ---: |
| Loss in row capacity | $9.9691676132\cdot10^{-8}$ | $9.99\cdot10^{-8}$ |
| Saving from the new pair code | $7.2387123941\cdot10^{-7}$ | $7.2370828815\cdot10^{-7}$ rounded here |
| Extra certified pair saving over the reference | | $2.96\cdot10^{-7}$ |

The direct verification is [Bills.fits and Bills.rich](Submission/Phase/Bills.lean).
The row width, the site multiplicities, the hash shared by the two
sides and the source-only filter are unchanged. The capacity allowed for
the row hash decreases. A shorter color prefix accommodates that decrease.

## 2. Reusing the geometric certificate

Write $s,t,r$ for the distances $BC,CA,AB$ and $S,T,R$ for their upper
bounds in the original comparison triangle. Write $i,j,k$ for its
positive variance masses and $x,y,z$ for the distances of the selected
point to $A,B,C$. The original certificate supplies a point satisfying

$$
ix^2+jy^2+kz^2 \leq
\frac{(K-lT-mR)^2}{W},\qquad
W=\frac{u^2}{i}+\frac{v^2}{j}+\frac{w^2}{k}.
$$

Here $l,m,u,v,w,K$ are the last six entries of
[Mirror.dims](Submission/Chord/Dimension.lean), in that order. The
identity follows from the same variance bound and slack inequality that
feed the original weighted Cauchy–Schwarz step. $K-lT-mR$ is positive.

Use primes for the new coefficients. After dividing the integer entries
by $10^{92}$, the changes in units of $10^{-9}$ are

| $l$ | $m$ | $u$ | $v$ | $w$ | $K$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| −50 | 0 | −50 | −155.46 | −50 | −140.53 |

The new target is $l't+m'r+u'x+v'y+w'z\leq K'$. First try the point
$B$ directly. Otherwise, by weighted Cauchy–Schwarz, it suffices to have

$$
W'\leq \rho^2 W,\quad \rho\geq 0,\quad
l't+m'r+\rho(K-lT-mR)\leq K'.
$$

[Reprice and repriced](Submission/Chord/Placed.lean) formalize this
implication. [Mirror.retune](Submission/Chord/Retune.lean) proves the
inequalities. When $T\geq t+10^{-5}$, choosing $\rho=1$ suffices.
For the remaining triangles, try the following rows in order.

| $10^{11}(1-\rho)$ | Upper bound on $j/i$ | Upper bound on $j/k$ |
| ---: | ---: | ---: |
| 8823 | 1.627 | 1.216 |
| 9093 | 1.627 | 0.861 |
| 9305 | 1.443 | 0.680 |
| 9575 | 1.070 | 0.543 |
| 9956 | 0.679 | 0.374 |
| 10579 | 0.243 | 0.148 |

In each row test $l't+m'r+\rho(K-lt-mr)\leq K'$. The test implies
the requested bound because $T\geq t$ and $R\geq r$. A failed test adds
a linear inequality for the next row. The last test follows from
$t\geq0$ and $r\leq1$.

To see why the ratio checks are linear, set $e=S+T+R-2$. The masses are
proportional to $a(2S-e), b(2T-e), c(2R-e)$, with $a,b,c$ fixed by
the original geometry. Clear the positive denominators. Lean uses the
failure of the direct test at $B$, the side bounds, and instances of

$$
4(\beta\gamma s+\gamma\alpha t+\alpha\beta r)
\leq (\alpha+\beta+\gamma)^2
$$

at $(4,5,4),(35,39,25),(25,39,35),(0,1,1)$, together with the preceding
failed row when applicable. Finally, $j(W'-\rho^2 W)$ is affine in
$j/i$ and $j/k$ with nonnegative coefficients for both. Substitution of
the two upper bounds proves the norm inequality. The original chord
subdivisions and polynomial certificates remain unchanged.

## 3. Accounting for the full algorithm

[Paint.Parameters](Submission/Paint/Parameters.lean) checks the rates
including the finite rounding terms. In units of $10^{-9}$, the prefix
shrinks by 100. The extra pair saving of 296 permits approximately 140.52
more units for subgroup interpolation and 155.46 fewer units for the
output dimension, leaving a small margin. The geometric bound drops by
140.53 while the remaining color cost increases by 100. The proof uses
a decrease of 40.51 in the internal time exponent, retaining slack for
the integer inequalities. All five correction inequalities are checked by
the application of [priced](Submission/Paint/Price.lean).

The word-RAM rate in [Joint.Final](Submission/Joint/Final.lean) is
approximately $1.81898961392617361092$. It lies strictly below the target
$986309958007636821540212360570578176215/542229570997246866534720640876570865493$,
about $6.52\cdot10^{-80}$ above the rate. The inherited compiler turns this slack into the
claimed Big O statement. [Joint.Rounding](Submission/Joint/Rounding.lean) proves that no
rational above the rate with a numerator below $10^{40}$ is smaller than the target. The additional theorem `Race.improves` checks
the strict comparison with He's fraction by exact rational arithmetic.

The reference README describes an infimum over a family with variable
source-count laws. Varying the row-count law changes that family. No
optimality claim for the enlarged family is needed here.

## 4. Checking the inherited polynomials

The two polynomial families used by the chord certificate are homogeneous
in three nonnegative variables. [Expand.lean](Submission/Chord/Expand.lean)
checks homogeneity recursively. For addition and subtraction it requires
equal degrees, for products it adds degrees, and for squares it doubles
the degree. Its theorem `Ex.rescale` then gives

$$
P(s,t,u)=s^d P(1,t/s,u/s) \qquad (s>0).
$$

It suffices to expand the two-variable polynomial on the right and check
that all coefficients are nonnegative. Continuity in the first coordinate
extends the result to $s=0$. This reduces the memory cost of kernel
evaluation. The original cone and road conclusions, their coefficients
and their domains are unchanged. This implementation change contributes
nothing to the exponent.
