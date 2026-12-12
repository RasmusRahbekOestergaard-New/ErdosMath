# Erdős Problem 111: an exposition of the proof

**Problem** ([erdosproblems.com/111](https://www.erdosproblems.com/111), Erdős–Hajnal–Szemerédi).
For a graph $G$ let $h_G(n)$ be the least number such that every subgraph of $G$ on $n$ vertices can
be made bipartite by deleting at most $h_G(n)$ edges. What is the behaviour of $h_G(n)$? Is it true that
$h_G(n)/n \to \infty$ for every graph $G$ with chromatic number $\aleph_1$?

**Answer to the second question: yes.** In fact more is true:

> **Theorem.** Let $C \ge 0$. If every finite subgraph of $G$ on $m$ vertices can be made bipartite
> by deleting at most $Cm$ edges, then $G$ is countably colourable.
>
> **Corollary.** If $G$ is not countably colourable (for example $\chi(G) = \aleph_1$), then
> $h_G(n)/n \to \infty$, along the whole sequence. No rate of growth comes with the proof.

The proof is due to Plasma AI (2026). It is formalised in Lean 4 + Mathlib in
[plasma-ai/erdos-111](https://github.com/plasma-ai/erdos-111), registered as
`PALOMAR-2026-10-19-000007`. This document gives the argument in ordinary mathematical language. It
follows Plasma's blueprint (`blueprint/proof.md`) and Lean development; I checked each step by hand and
filled in the details below. The first question (the exact behaviour of $h_G(n)$) is open-ended and is
not addressed.

---

## 0. Notation

All graphs are simple. A *sign assignment* is a map $\sigma : V \to \{\pm 1\}$. An edge is
*monochromatic* under $\sigma$ when its two ends get the same sign.

For a finite edge set $E$, let $\operatorname{cost}(E) = \min_\sigma \#\{\text{monochromatic edges of } E\}$.
Deleting the monochromatic edges of a sign assignment leaves a bipartite graph. Conversely, a
2-colouring of $E \setminus D$ has all its monochromatic edges in $D$. So $\operatorname{cost}(E)$ is
exactly the least number of edges of $E$ whose deletion leaves it bipartite.

Call $G$ **$C$-linear** if $\operatorname{cost}(E) \le C|s|$ for every finite vertex set $s$ and
every set $E$ of edges of $G$ inside $s$. The hypothesis of the Theorem says exactly this. A
$C$-linear graph stays $C$-linear when we pass to induced subgraphs.

---

## 1. The Corollary from the Theorem

Let $G$ be not countably colourable and fix $K \ge 0$. Call a pair $(s, E)$ a *witness* if $s$ is a
finite vertex set, $E$ is a set of edges inside $s$ and $\operatorname{cost}(E) > 2K|s|$.

By Zorn's lemma, take a maximal family $\mathcal F$ of witnesses with pairwise disjoint vertex sets.

**$\mathcal F$ is uncountable.** Otherwise the union $S$ of its vertex sets is countable. By
maximality, $G - S$ has no witness, so it is $2K$-linear. The Theorem then gives a colouring of
$G - S$ by the even numbers. Colour $S$ injectively by the odd numbers. Together this is a proper
colouring of $G$ by $\mathbb N$, a contradiction.

**Packing.** The pairs $(|s|, \operatorname{cost}(E))$ for $(s,E)\in\mathcal F$ lie in
$\mathbb N^2$, so infinitely many members share one size $v \ge 1$ and one cost $b > 2Kv$. Let
$n \ge 2v$, put $q = \lfloor n/v \rfloor$ and take $q$ of these members. Add $n - qv$ further vertices
to get a vertex set of size $n$; this is possible because $V$ is uncountable. Cost is additive over
vertex-disjoint edge sets, so
$$h_G(n) \ \ge\ qb\ >\ 2Kqv\ \ge\ 2K(n - v)\ \ge\ Kn .$$

So $h_G(n) > Kn$ for all $n \ge 2v$. Since $K$ was arbitrary, $h_G(n)/n \to \infty$. If
$\chi(G) = \aleph_1$ then $G$ has no colouring by $\mathbb N$, so the Corollary applies. $\square$

---

## 2. Proof of the Theorem: overview

The proof is by induction on $|V|$. A countable graph is coloured injectively. So let $V$ be
uncountable and let $G$ be $C$-linear.

1. Split $V$ into *layers* $L_\xi$ ($\xi < \kappa$, where $\kappa$ is the initial ordinal of $|V|$),
   each of size $< |V|$. By induction each layer is countably colourable. It remains to handle edges
   *between* layers. For $v \in L_\xi$, its **trace** $T(v)$ is the set of its neighbours in earlier
   layers.
2. Build a random sign assignment $\sigma$ (a probability law on $\{\pm1\}^V$) such that every
   vertex $v$ with infinite trace satisfies
   $$\textstyle\sum_{u \in T(v)} \Pr[\sigma_u = \sigma_v] \ \le\ C. \tag{$\ast$}$$
   Informally, $v$ disagrees with almost all of its back-neighbours. This is the heart of the proof
   (§§3–6).
3. View the signs $\sigma_v$ as unit vectors in $L^2$. A Hilbert-space argument partitions them into
   countably many classes such that, within a class, $\Pr[\sigma_u=\sigma_v] \ge \eta/2 > 0$ (§7).
   By $(\ast)$, a vertex then has only finitely many back-neighbours in its own class. Greedy
   colouring along the layers then finishes the proof (§8).

The layers have to be chosen so that a finite configuration attached to an earlier part of the
chain can always be *copied* inside the next layer. That is what makes step 2 possible.

---

## 3. Closure chains

**Closure.** Let $M \subseteq N \subseteq V$. Say that $N$ is **closed over** $M$ if the following
holds. Let $R, D \subseteq N$ be finite, and let $f : \{1,\dots,m\} \to V$ be injective with values
outside $M \cup D \cup R$. Then there is an injective $g$ with values in $N \setminus (M \cup D \cup R)$
that realises the same *diagram over $R$*: $g(i) \sim g(j) \iff f(i) \sim f(j)$, and
$g(i) \sim r \iff f(i) \sim r$ for $r \in R$.

So a finite configuration hanging off roots in $N$ and lying outside $M$ has a copy over the same
roots inside $N \setminus M$. The avoidance set $D$ lets us take many copies that are pairwise
disjoint. This is the only property of "elementary submodels" the argument uses.

*Existence.* For any $M$ and $X$ there is an $N \supseteq M \cup X$ closed over $M$ with
$|N| \le \max(|M| + |X|, \aleph_0)$. Build $N$ in $\omega$ rounds. In each round, for every request
$(R, D, m, \text{diagram})$ with $R, D$ finite subsets of the current set, add one realisation outside
$M \cup D \cup R$ if one exists in $V$. There are at most $\max(|N_k|,\aleph_0)$ requests in each round,
and each adds finitely many vertices. Every request about the final union already appears at some
finite round.

**Chain.** Let $\kappa$ be the initial ordinal of $|V|$ and enumerate $V = \{v_\xi : \xi<\kappa\}$.
Put $N_0 = \emptyset$. Let $N_{\xi+1}$ be closed over $N_\xi$ and contain $N_\xi \cup \{v_\xi\}$. At
limits take unions. Then $|N_\xi| \le \max(|\xi|, \aleph_0) < |V|$ for $\xi<\kappa$, and the
$N_{\xi}$ cover $V$.

The **layer** of $v$ is the least $\xi$ with $v \in N_{\xi+1}$. Write $L_\xi = N_{\xi+1}\setminus N_\xi$.
The trace of $v \in L_\xi$ is $T(v) = N(v) \cap N_\xi$. Every layer has fewer than $|V|$ vertices.

---

## 4. Patterns and the invariant $J$

A **pattern over $N$** is a triple $P = (R, S, E)$ where $R \subseteq N$ is a finite set of roots,
$S$ is a finite set of new vertices *outside* $N$, and $E$ is a finite set of edges of $G$, each
meeting $S$ and lying inside $R \cup S$.

Given signs $\tau$ on $R$, the **extension cost** $\operatorname{ext}_P(\tau)$ is the least number of
monochromatic edges of $E$ when the signs on $S$ are chosen freely. It depends only on $\tau|_R$.

> **Invariant $J(N, \nu)$.** For a law $\nu$ on $\{\pm1\}^V$: every pattern $P = (R,S,E)$ over
> $N$ has $\mathbb E_\nu[\operatorname{ext}_P(\sigma)] \le C|S|$.

Two facts:

* $J(N,\nu)$ depends only on the finite-dimensional marginals of $\nu$ on $N$.
* **Base case.** $J(\emptyset, \nu)$ holds for *every* $\nu$. A pattern over $\emptyset$ has no
  roots, so $\operatorname{ext}_P \le \operatorname{cost}(E) \le C|S|$ by $C$-linearity.

This is the only place where $C$-linearity is used directly. Everything else propagates $J$.

---

## 5. The successor step

Fix $M \subseteq N$ with $N$ closed over $M$, and a law $\nu$ satisfying $J(M,\nu)$.

### 5.1 Lemma D (derived signs)

Let $y \notin M$ have infinitely many neighbours in $M$, enumerated injectively as $a_0, a_1, \dots$.

* *Stars.* For a finite set $B$ of neighbours of $y$ in $M$, the star $(B, \{y\}, \{yb : b\in B\})$
  is a pattern over $M$. Its extension cost is the size of the minority sign on $B$. So
  $\mathbb E_\nu[\min(\#_+ B, \#_- B)] \le C$.
* *Almost surely, only finitely many exceptions.* The minority count on $\{a_0,\dots,a_{L-1}\}$ is
  non-decreasing in $L$, with expectation $\le C$. By monotone convergence its limit is a.s.
  finite. Hence a.s. exactly one sign occurs infinitely often along $(\sigma_{a_n})$. Call it the
  **derived sign** $s_y(\sigma)$. It is a measurable function of countably many coordinates in $M$,
  and a.s. only finitely many $\sigma_{a_n}$ differ from it.
* *Sum bound.* For finite $B \subseteq N(y)\cap M$, the star on $B \cup \{a_0,\dots,a_{L-1}\}$ has
  minority at least $\min(\#\{u\in B:\sigma_u\ne s_y\},\ \#\{n<L : \sigma_{a_n} = s_y\})$. The
  second term tends to $\infty$ a.s. By Fatou,
  $$\textstyle\sum_{u \in B} \nu(\sigma_u \ne s_y) \le C.$$

### 5.2 Forcing

Let $X$ be the set of vertices of $N\setminus M$ with infinitely many neighbours in $M$. Define the
*forced* assignment by $\sigma_y \mapsto -s_y(\sigma)$ for $y \in X$, keeping all other
coordinates. Let $\Lambda$ be the image law. Since $s_y$ depends only on coordinates in $M$:

* $\Lambda$ has the same marginals on $M$ as $\nu$;
* for $u \in M$ adjacent to $y$, $\Lambda(\sigma_u = \sigma_y) = \nu(\sigma_u \ne s_y)$. So
  every $y\in X$ satisfies $(\ast)$ under $\Lambda$, by Lemma D.

What remains is to also achieve $J(N, \cdot)$ without disturbing the marginals on $M \cup X$.

### 5.3 The key inequality

Let $P_1,\dots,P_r$ be patterns over $N$, $P_i = (R_i,S_i,E_i)$, with weights $\rho_i \ge 0$. Let
$W \subseteq N \setminus M$ be a finite set containing every root that lies in neither $M$ nor $X$.
Then
$$\mathbb E_\Lambda\Big[\min_{\eta \in \{\pm1\}^W}\ \sum_i \rho_i \operatorname{ext}_{P_i}(\sigma \text{ with } W \leftarrow \eta)\Big]\ \le\ C \sum_i \rho_i |S_i| .$$

*Proof.* Fix an integer $k \ge 1$ and put $m_i = \lceil k\rho_i\rceil$.

1. **Copies.** Because $N$ is closed over $M$, we can choose $m_i$ copies of $S_i$ over $R_i$, for
   each $i$. They lie in $N\setminus M$, are pairwise disjoint, avoid all roots, and carry copies of
   the edges $E_i$ (as edges of $G$). Use the avoidance set $D$ to keep them disjoint.
2. **One big pattern over $M$.** Let $P^*_L$ be the pattern over $M$ with:
   * new vertices: the roots in $X \cup W$, together with all the copies;
   * roots: the roots in $M$, and $a^y_0,\dots,a^y_{L-1}$ for each root $y \in X$;
   * edges: the stars from each such $y$ to $a^y_0,\dots,a^y_{L-1}$, and all copied edges.

   Its new vertices are in $N\setminus M$, so it is a pattern over $M$. By $J(M,\nu)$,
   $$\mathbb E_\nu[\operatorname{ext}_{P^*_L}] \le C\big(|R_X| + |W| + \textstyle\sum_i m_i|S_i|\big).$$
3. **Pointwise lower bound.** Fix $\sigma$ outside a null set. Take $L$ larger than the number of
   exceptions along every $(a^y_n)$ plus $\sum_i m_i|E_i|$. Consider any choice of signs on the new
   vertices of $P^*_L$.
   * If every root $y\in X$ gets its forced sign $-s_y(\sigma)$, then with $\eta$ the chosen signs
     on $W$, each copy of $P_i$ costs at least $\operatorname{ext}_{P_i}(\text{forced }\sigma, W\leftarrow\eta)$.
     The total is at least $\sum_i m_i \operatorname{ext}_{P_i} \ge k\sum_i\rho_i\operatorname{ext}_{P_i}$.
   * If some $y$ gets $s_y(\sigma)$, then all but finitely many of its $L$ star edges are
     monochromatic. That alone exceeds $\sum_i m_i |E_i| \ge k\sum_i\rho_i|E_i|$, which bounds $k$
     times the integrand.

   Either way $\operatorname{ext}_{P^*_L}(\sigma) \ge k\cdot(\text{integrand at the forced }\sigma)$
   for all large $L$.
4. **Limits.** By Fatou in $L$,
   $k\,\mathbb E_\Lambda[\min_\eta\cdots] \le C(|R_X|+|W|) + C\sum_i\lceil k\rho_i\rceil|S_i|$.
   Divide by $k$, use $\lceil k\rho_i\rceil \le k\rho_i+1$, and let $k\to\infty$. $\square$

The copies are where closure is used. The stars are what make the forced signs "free": deviating
from a forced sign costs more than any of the copied patterns could ever save.

### 5.4 Lemma S

> There is a law $\nu'$ that has the same marginals as $\nu$ on $M$, satisfies $J(N,\nu')$, and gives
> every $y\in N\setminus M$ with infinite trace in $M$ the bound $(\ast)$.

*Proof.* Fix a finite family of patterns over $N$. Let $U$ be its roots in $M\cup X$ and $W$ its
other roots. A *coupling* chooses the signs on $W$ as a function of the signs on $U$. There are
finitely many such functions; they are the pure strategies.

For every weight vector $\rho\ge0$, the pointwise minimising coupling has expected weighted cost at
most $C\sum\rho_i|S_i|$, by the key inequality. A finite minimax lemma (Hahn–Banach separation in
$\mathbb R^r$) then gives one *mixture* of couplings that meets every constraint
$\mathbb E[\operatorname{ext}_{P_i}] \le C|S_i|$ at once. Resampling the signs on $W$ this way keeps
the marginals of $\Lambda$ on $M\cup X$.

Index these laws by finite families of patterns and take a limit along an ultrafilter finer than
the filter of finite families. Use limits of finite-dimensional marginals plus Kolmogorov extension
for $\{\pm1\}$-valued coordinates. Each condition involved concerns finitely many coordinates and is
closed: each instance of $J(N,\cdot)$, each instance of $(\ast)$, and agreement with $\Lambda$ on
$M\cup X$. So each passes to the limit. $\square$

---

## 6. Proposition L: the law along the chain

> There is a law $\mu$ under which every vertex with infinite trace satisfies $(\ast)$.

Prove by transfinite induction on $\xi\le\kappa$: there is a law satisfying $J(N_\zeta,\cdot)$ for
all $\zeta\le\xi$ and $(\ast)$ at every vertex of layer $<\xi$.

* $\xi = 0$: the base case of §4.
* $\xi+1$: apply Lemma S to $N_\xi\subseteq N_{\xi+1}$. The marginals on $N_\xi$ are unchanged. Those
  marginals carry every earlier $J$ and every earlier $(\ast)$, since all the vertices involved lie in
  $N_\xi$. Lemma S adds $J(N_{\xi+1},\cdot)$ and $(\ast)$ on $L_\xi$.
* $\xi$ limit: take an ultrafilter limit of the laws at stages $\zeta<\xi$. A pattern over $N_\xi$
  has finitely many roots, all in some $N_{\zeta_0}$ with $\zeta_0<\xi$, so it is a pattern over
  $N_{\zeta_0}$. The laws at stages $\ge\zeta_0$ satisfy it, and so does the limit. The same holds for
  each $(\ast)$.

At $\xi = \kappa$ every vertex has layer $<\kappa$. $\square$

The induction carries only a statement ("some law exists"), not a coherent family of laws, because
every condition survives ultrafilter limits.

---

## 7. Proposition C: countably many "non-antipodal" classes

> The unit vectors of any real Hilbert space can be split into countably many classes. Within each
> class there is an $\eta>0$ with $1+\langle x,y\rangle\ge\eta$ for all $x, y$ in the class.

*Proof.* Fix a Hilbert basis $(b_i)$. A unit vector $x$ has a non-zero coordinate, and only finitely
many coordinates of size $\ge\varepsilon$ for each $\varepsilon > 0$. So there are rationals
$0<q_2<q_1$ such that some coordinate has $|x_i|\ge q_1$ and every coordinate with $|x_i|<q_1$ has
$|x_i|\le q_2$. (Let $a=\max_i|x_i|$ and let $a'$ be the largest coordinate size in $[a/2,a)$, or
$a/2$ if there is none; take rationals $a'<q_2<q_1<a$.) Let $S(x) = \{i : |x_i|\ge q_1\}$, a non-empty finite set. Fix once and for all a
choice function $c$ on non-empty finite sets of indices. Classify $x$ by the triple
$(q_1, q_2, \operatorname{sign} x_{c(S(x))})$. There are countably many classes.

Now take $x, y$ in one class.

* If $S(x)\ne S(y)$, some index $i$ has $|x_i|\ge q_1$ and $|y_i|\le q_2$ (or vice versa), so
  $\|x+y\|\ge q_1-q_2$.
* If $S(x)=S(y)$, the index $c(S(x))$ is shared and the signs agree, so $\|x+y\|\ge 2q_1$.

Either way $1+\langle x,y\rangle = \tfrac12\|x+y\|^2\ge\tfrac12(q_1-q_2)^2$. $\square$

**Application.** In $L^2(\mu)$ the signs $\sigma_v$ are unit vectors with
$1+\langle\sigma_u,\sigma_v\rangle = 2\Pr[\sigma_u=\sigma_v]$. So $V$ splits into countably many
classes such that, within a class, $\Pr[\sigma_u=\sigma_v]\ge\eta/2$.

---

## 8. Lemma T and the end of the induction

Fix a class $Q$ and a vertex $v\in Q$. Its neighbours in earlier layers lie in $T(v)$.

* If $T(v)$ is finite, there are finitely many of them.
* If $T(v)$ is infinite, each such neighbour in $Q$ contributes at least $\eta/2$ to the sum in
  $(\ast)$, which is $\le C$. So there are at most $2C/\eta$ of them.

Inside $Q$, colour greedily by well-founded recursion on the layer: give $v$ the least natural number
not used by its finitely many earlier-layer neighbours in $Q$. Colour each layer by $\mathbb N$ using
the induction hypothesis (layers have $<|V|$ vertices and are $C$-linear). Then colour $v$ by the
triple
$$(\text{class of } v,\ \text{greedy colour},\ \text{colour inside its layer}) \in \mathbb N^3 .$$
The three coordinates handle three kinds of edges:

* an edge between different classes differs in the first coordinate;
* an edge between different layers within one class differs in the second;
* an edge inside a layer differs in the third.

This is a proper colouring by a countable set, which completes the induction and the proof. $\blacksquare$

---

## 9. Remarks

* **No rate.** The proof gives $h_G(n)/n\to\infty$ but no explicit growth rate.
* **Related results.** Erdős–Hajnal–Szemerédi constructed $G$ with $\chi(G)=\aleph_1$ and
  $h_G(n)\ll n^{3/2}$. The formal-conjectures file for Problem 111 also records, as solved with a
  Lean proof (`PALOMAR-2026-11-27-000058`, attributed to Tanner Clary with AI assistance), Erdős's
  conjecture that $n^{1+\varepsilon}$ is achievable for every $\varepsilon > 0$. I have not reviewed
  that proof.
* **Lean statements.** `Bridge.lean` in this folder proves in Lean that Plasma's `Challenge.lean`
  statement and the formal-conjectures statement `erdos_111` are equivalent. See the README.
