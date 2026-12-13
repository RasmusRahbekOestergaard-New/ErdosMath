# Exact results for blow-ups of C₅ and the Grötzsch graph

Notation is as in `../README.md`. f_H(x) is the smallest edge density of a half in the blow-up
of H with class weights x. "H is fine" means max_x f_H(x) ≤ 1/50. If H is fine, then every
blow-up of H, and every graph homomorphic to H, has a half spanning at most n²/50 edges.

## 1. C₅ is fine (hand proof; the integer version is formalised in `../Erdos128/Blowup.lean`)

Let the weights be a_0,…,a_4 (indices mod 5). Let P = max_i (a_i + a_{i+2}) be the largest weight
of a non-adjacent pair. The five non-adjacent pairs cover every class twice, so their weights
sum to 2 and P ≥ 2/5. If P ≥ 1/2, an independent set holds half the weight and f = 0. So assume
P = a_i + a_{i+2} < 1/2.

Since a_{i+1} + a_{i+3} ≤ P and a_{i+1} + a_{i+4} ≤ P, and a_{i+1}+a_{i+3}+a_{i+4} = 1 − P, we get
a_{i+3}, a_{i+4} ≥ 1 − 2P ≥ 1/2 − P. Take classes i and i+2 fully. Then add 1/2 − P of class
i+3, which costs (1/2 − P)·a_{i+2} edges, or of class i+4, which costs (1/2 − P)·a_i edges. The
cheaper choice costs at most

    (1/2 − P)·P/2 ≤ (1/2 − 2/5)·(1/5) = 1/50,

because P(1/2 − P)/2 decreases on [1/4, 1/2]. Equality holds only for the balanced C₅. ∎

## 2. Grötzsch graph: labels, apex weight 0

The vertices are u_0..u_4 (outer 5-cycle), w_0..w_4 with w_i ~ u_{i−1}, u_{i+1}, and the apex z
adjacent to every w_i. In code they are indices 0–4, 5–9 and 10.

**Apex weight c = 0.** w_i ↦ u_i is a homomorphism from G − z to C₅. A half in the merged C₅
blow-up pulls back to a half of the same weight with no more edges. So by §1, f ≤ 1/50. ∎

Formalised in Lean: `../Erdos128/Grotzsch.lean` (`grotzsch_apex_zero`, through the weighted
fold lemma `exists_half_le_of_badIn_eq_zero` of `../Erdos128/StrongSlab.lean`).

## 3. Grötzsch graph, D₅-symmetric weights, apex weight c > 0 (exact certificate)

Symmetric weights are a on every u_i, b on every w_i and c on z, with 5a + 5b + c = 1. They form
a triangle with corners C₅ = (a = 1/5), shadows = (b = 1/5) and apex = (c = 1).

**Closed form near C₅.** Let H\* be the half with U_0, U_2, W_0, W_2, Z whole plus
t = 1/10 − 3c/5 of U_3. It has 2bc + t(a + b) edges. Exactly,

    1/50 − e(H*) = c · (7/50 − 2b − 3c/25)        (checked with sympy).

H\* is feasible when c ≤ 1/6 and b ≤ 1/10 + 2c/5. So f ≤ 1/50 in that region whenever
2b + 3c/25 ≤ 7/50. This covers a neighbourhood of the tight point and the c = 0 edge.
Formalised in Lean as `grotzsch_Hstar` in `../Erdos128/Grotzsch.lean`. There the condition
b ≤ 1/10 + 2c/5 is dropped, because 2b + 3c/25 ≤ 7/50 already implies it.

**Whole triangle.** `certify.py` subdivides the triangle in exact rational arithmetic. Each cell
gets an explicit half y(x), an affine function of the weights. The half is one of two kinds:

* (S, p): the classes in S whole, plus 1/2 − x(S) of class p;
* (S, p₁, p₂, δ): the classes in S whole, class p₁ minus a constant δ, and the rest from class p₂.

The second kind joins two halves of the first kind across the line where one of them stops
being feasible.

A cell is accepted when both of these hold:

* 0 ≤ y ≤ x at its three corners. The constraints are linear, so this gives feasibility on the
  whole cell.
* All degree-2 Bernstein coefficients of 1/50 − e(y(x)) are ≥ 0.

Result: **93 cells, 39 distinct halves, no failures**. The certificate is in
`symmetric_certificate.json`. `verify_certificate.py` checks it independently, again in exact
arithmetic: it replays the bisection from the whole triangle, which proves that the cells tile
it, and it re-checks every cell.

```bash
python3 certify.py 24          # rebuilds symmetric_certificate.json (about a minute)
python3 verify_certificate.py  # OK: 93 cells tile the triangle; ...
```

**Theorem (exact).** Every blow-up of the Grötzsch graph with D₅-symmetric class proportions,
for any apex weight, has a half spanning at most n²/50 edges.

## 4. Local lemma: within 3/100 of any C₅ face (all triangle-free templates)

Formalised in Lean: `../Erdos128/Slab.lean` (`Erdos128.Slab.exists_half_le` and
`exists_half_le_of_offCycle_le`), with no `sorry` and only the standard axioms.

**Lemma (C₅ slab).** Let H be any triangle-free template, C = v₀v₁v₂v₃v₄ an induced 5-cycle in H,
and x any weighting. Every vertex outside C has 0, 1 or 2 neighbours on C. Two neighbours
cannot be adjacent on C, which would form a triangle, and three would contain two adjacent ones.
Call a vertex with 2 neighbours v_{j−1}, v_{j+1} a *shadow of v_j*. Call one with 1 neighbour v_q
a *single*, and one with 0 neighbours *free*. Let

* U = the singles and free vertices, ε = x(U);
* B = Σ x_u x_v over edges uv with u ∈ U and v ∉ C.

Then

    f_H(x) ≤ max(0, 1/50 − 3ε/100) + B.

**Corollary.** If the total weight outside C is W ≤ 3/100, then B ≤ εW and f_H(x) ≤ 1/50. So no
counterexample lies within weight 3/100 of any induced C₅. This makes no assumption about the
weights on C: the slab around the whole C₅ face is covered, not only the balanced point.

**Proof.**

*Folding.* Map each vertex of H to a position in Z₅:

* v_j goes to j, and a shadow of v_j goes to j;
* a single with neighbour v_q goes to q − 1 or q + 1 (to be chosen);
* a free vertex goes to any position.

Call an edge *bad* if its endpoints go to equal or non-adjacent positions. No edge with an
endpoint on C is bad:

* C is induced, so its edges go to cycle edges.
* A shadow of v_j is adjacent on C only to v_{j±1}.
* A single goes next to its only neighbour on C.
* A free vertex has no neighbour on C.

No edge between two shadows is bad. Shadows of v_j and of v_k with k ∈ {j, j ± 2} have a common
neighbour on C (v_{j+1}, or v_{j±1}), so an edge between them would close a triangle. So every
bad edge joins a vertex of U to a vertex outside C, and the total weight of bad edges is at most B.

*Pull-back.* Let m_j be the total weight sent to position j, so Σ m_j = 1. Let y′ be a half of
the C₅ blow-up with weights m. Setting y_v = x_v · y′_j / m_j for v at position j gives a half of
H with e(y) ≤ e_{C₅}(y′) + B. The edges between adjacent positions j, k weigh at most y′_j y′_k,
and the bad edges weigh at most B.

*Choosing the folding.* Let m⁰ be the folded weights of C and the shadows alone, so Σ m⁰ = 1 − ε.
Let P⁰_i = m⁰_i + m⁰_{i+2}, so Σ_i P⁰_i = 2(1 − ε). For each i, fold so that as much of U as possible
lands in positions i or i + 2:

* a free vertex always can;
* a single with neighbour v_q can exactly when q ∈ {i − 1, i + 1, i + 3}, i.e. for 3 of the 5 values of i.

With this folding, P_i ≥ P⁰_i + (weight of U that landed in i, i + 2). Averaging over i:

    max_i P_i ≥ (2(1 − ε) + 3ε_single + 5ε_free)/5 ≥ 2/5 + ε/5.

*C₅ lemma.* By §1, with P = max_i (m_i + m_{i+2}):

* if P < 1/2, then f_{C₅}(m) ≤ (P/2)(1/2 − P) = 1/50 − (3/20)(P − 2/5) − (P − 2/5)²/2;
* if P ≥ 1/2, then f_{C₅}(m) = 0.

The bound decreases in P, so with P ≥ 2/5 + ε/5 we get f_{C₅}(m) ≤ max(0, 1/50 − 3ε/100).
Adding B finishes the proof. ∎

For the Grötzsch graph's outer cycle, z is free and the w_i are shadows. Its symmetric version
is the identity for H\* in §3. There, including z gives a better constant: 7c/50 instead of 3c/100.

`slab_test.py` checks the general inequality numerically. On all 31 induced C₅'s of the Grötzsch
graph, an adversarial search found max(f − bound) = 0. Random tests near every face of every
TF-MTF template on at most 13 vertices also found no violation.

## 5. Grötzsch graph, general weights: open

The general case has 11 weights, so the weight simplex is 10-dimensional. It is not proved
here. Numerically the maximum is exactly 1/50, at the balanced C₅ faces (see `../search`). Section 4
proves that every weighting within 3/100 of a C₅ face is fine. What remains open is the part of
the simplex at least that far from all 31 faces.

`explore.py` tests just two kinds of halves: halves that avoid z (E) and halves that contain all
of z (I). The minimum of the two stays below 1/50 everywhere tested, with an adversarial
maximum of 50·min(E, I) = 0.9995 next to a C₅ face.

A direct certificate by subdivision, like §3, does not scale. In 10 dimensions a single affine
half certifies cells only up to a radius of about 0.03–0.05, which would need ~10¹³ cells.
A proof of the general case needs a structural reduction first, for example local optimality
conditions at a maximiser, or a reduction to the symmetric case.

**Symmetrization does not reduce the general case to §3.** One might hope that f(x) ≤ f(x̄),
where x̄ is the average of x over the 10 automorphisms (D₅). That is false.
`symmetrization_test.py` finds x = (u: 0, 0, .044, .199, .155; w: 0, 0, .041, .200, .159;
z: .201) with 50·f(x) = 0.994 but 50·f(x̄) = 0.795. That x is close to the balanced blow-up of
the induced 5-cycle z–w₄–u₃–u₄–w₃. The Grötzsch graph has 31 induced C₅'s, in 6 orbits under D₅, of sizes 1, 5, 5, 5, 10 and 5.
The outer cycle is one orbit by itself, and the cycle z–w₄–u₃–u₄–w₃ lies in a 10-element orbit.
Every one of them is tight, and averaging spreads all of them except the outer cycle away
from 1/50. The symmetric triangle only passes through the outer-cycle face.

## 6. Away from the C₅ faces (numerical study, Grötzsch graph)

`away_region.py` reproduces everything in this section. All numbers come from random starts
plus hill climbing, so they are evidence, not proof.

**Weight off the cycle is the wrong distance.** Let δ be the smallest weight off any induced C₅.
Then f stays close to 1/50 well outside the 3/100 slab:

| every induced C₅ carries at most | max 50·f found |
|---|---|
| 97% | 0.996 |
| 90% | 0.994 |
| 85% | 0.989 |
| 80% | 0.932 |
| 70% | 0.930 |

The reason is that a cycle class can be split between the cycle vertex and its shadow. After
folding, the weights are still a balanced C₅, so the split costs f almost nothing: the drop is
second order, like the −ε²/25 along symmetric shadows. So the near-tight set is the set of
*folded* faces, not the 31 balanced points. §4 already covers a folded face when the singles and
free vertices are light. Its weak spot is the term B, which counts their edges to heavy shadows.

**Fold lemma (general).** This is steps 2 and 4 of §4, without the averaging. Let π : V → Z₅
be any map, m_j = x(π⁻¹(j)), P = max_i (m_i + m_{i+2}), and let Bad_π be the weight of the edges
uv with π(u) − π(v) ∉ {±1}. Then

    f_H(x) ≤ ψ(P) + Bad_π,   ψ(P) = (P/2)(1/2 − P) for P < 1/2,  ψ(P) = 0 for P ≥ 1/2.

The pull-back of the C₅-lemma half has at most Bad_π extra edge weight. The slab lemma is the
special case where the map is chosen per target position and averaged.

**The fold bounds leave only a small central region.** For the Grötzsch graph there are 208
maps that respect some induced C₅. These send cycle vertices to their positions, and send every
other vertex to a position whose two cycle-neighbours contain all of its neighbours on the
cycle. The minimum of their fold bounds is ≤ 1/50 everywhere except on a small central region:

* it is about 3·10⁻⁵ of the simplex by volume;
* on it, u_i ∈ [0.05, 0.17], w_i ∈ [0.01, 0.14] and z ∈ [0.07, 0.17] (approximately);
* on it, 50·f ≤ 0.92 (adversarial) and ≤ 0.76–0.80 on random samples.

So the leftover region has a margin of at least about 8%.

**Other observations.** The slab bound, together with halves whose whole classes span at most
one edge, already gives max 50·f ≤ 0.998 numerically. Independent-set halves alone (no internal
edge) are not enough.

**Possible route to a full proof for the Grötzsch graph:**

1. *Near the folded faces.* (Done in §7.) Strengthen the slab lemma so that a single is folded away from heavy
   shadow neighbours, not only to maximise the imbalance. Then prove it analytically, like §4.
   This region has no margin (f is flat to second order along shadow splits), so it needs a
   lemma, not a computation.
2. *Middle region.* Certify fold bounds cell by cell. Each fold bound is a global quadratic upper
   bound, valid without feasibility side conditions, so cells can be large. The Lean
   pull-back and C₅ lemma of `Erdos128/Slab.lean` already contain the proof of the fold lemma.
   The fold lemma itself is now formalised as `exists_half_fold` in `Erdos128/StrongSlab.lean`.
3. *Central leftover.* Use direct halves with exact Bernstein cells (as in §3), using the ≥ 8%
   margin on a region about 0.1 wide in each coordinate.

## 7. Strengthened slab lemma (all triangle-free templates)

Formalised in Lean: `../Erdos128/StrongSlab.lean`, theorem `Erdos128.Slab.exists_half_le_strong`.
The folds π_i are `lfold G c σ i`, (F) is `Feasible`, ε* is `epsStar` and B̄ is `Bbar`.

This strengthens §4 so that it covers the folded faces of §6, including the case of singles
next to heavy shadows. At the point where §4 failed, the optimal half is the §4 half for one
target position. What broke §4 was its term B, which also counted edges into classes the half
does not use. Two changes fix this:

* only bad edges *inside* the half are counted;
* a single that cannot land in the two full classes is parked in the one class the half never uses.

**Setting.** As in §4: H is triangle-free, C = v₀…v₄ is an induced 5-cycle, and every other vertex
is a shadow of some v_j, a single with neighbour v_q, or free. Put ε* = x(singles) + 3·x(free). Fix
a *lean* σ_u ∈ {±1} for every single u. For each target i ∈ Z₅ define the fold π_i:

| vertex | π_i |
|---|---|
| v_j, or a shadow of v_j | j |
| free | i |
| single with q = i − 1 | i |
| single with q = i + 3 | i + 2 |
| single with q = i + 1 | q + σ_u (that is, i or i + 2) |
| single with q = i or i + 2 | i + 1 (the unused class) |

Every row sends a single next to its neighbour on C. Let m⁽ⁱ⁾_j = x(π_i⁻¹(j)) and
P_i = m⁽ⁱ⁾_i + m⁽ⁱ⁾_{i+2}. For p ∈ {i+3, i+4}, let Bad_{i,p} be the weight of the edges uv with
π_i(u), π_i(v) ∈ {i, i+2, p} and π_i(u) − π_i(v) ∉ {±1}. Put B̄ = (1/10) Σ_i Σ_{p ∈ {i+3, i+4}} Bad_{i,p}.

*Feasibility (F):* for every i, P_i ≤ 1/2 and 1/2 − P_i ≤ min(m⁽ⁱ⁾_{i+3}, m⁽ⁱ⁾_{i+4}). This
holds near any balanced folded C₅, where all pairs weigh about 2/5 and all classes about 1/5.

**Lemma.** Under (F), for every choice of leans,

    f_H(x) ≤ 1/50 − 3ε*/100 − ε*²/50 + B̄.

**Proof.**

*The ten halves.* For each target i and each p ∈ {i+3, i+4}, let y_{i,p} take the classes
π_i⁻¹(i) and π_i⁻¹(i+2) whole, plus the fraction τ = t_i/m⁽ⁱ⁾_p of the class π_i⁻¹(p), where
t_i = 1/2 − P_i. (F) gives τ ∈ [0, 1], and Σ y = 1/2.

*Cost of one half.* Only class p is adjacent to one of the two full classes, namely to
a = i+2 if p = i+3 and to a = i if p = i+4. The edges between p and a weigh at most
τ·m_p·m_a = t_i·m_a. Every other edge inside the half is bad, so
e(y_{i,p}) ≤ t_i·m⁽ⁱ⁾_a + Bad_{i,p}.

*Averaging.* The minimum is at most the average over the 10 halves. The two choices of p give
a = i and a = i + 2, so

    f ≤ (1/10) Σ_i (1/2 − P_i)·P_i + B̄.

The function g(P) = (1/2 − P)P is concave, so by Jensen the average of g(P_i) is at most g(P̄),
where P̄ = (1/5) Σ_i P_i.

*Counting.* Each vertex counts in P_i for a certain number of targets i:

* a cycle vertex or shadow: 2 targets;
* a single: 3 targets (q ∈ {i−1, i+1, i+3});
* a free vertex: all 5.

So Σ_i P_i ≥ 2 + ε*, and P̄ ≥ 2/5 + ε*/5 ≥ 1/4.

*Conclusion.* g decreases on [1/4, ∞), so

    f ≤ ½·g(2/5 + ε*/5) + B̄ = 1/50 − 3ε*/100 − ε*²/50 + B̄. ∎

**What it covers.** Every bad edge inside a half has an endpoint in U that sits in a full class.
A single sits there in 6 of the 10 halves, and a free vertex in all 10. So
B̄ ≤ Σ_{singles} 0.6·x_u·W_u + Σ_{free} x_u·W_u, where W_u is the weight of u's neighbours off C.
This alone already gives f ≤ 1/50 under (F) when every single has W_u ≤ 1/20 and every free
vertex has W_u ≤ 9/100. That is wider than the 3/100 of §4.

The real gain is finer, through the leans. Let a single u at q have a shadow neighbour s of v_j.
Triangle-freeness forces j ∈ {q, q ± 2}.

* If j = q, the edge us is never bad.
* If j = q ± 2, the edge is bad inside a half in only 2 of the 10 halves, when u leans towards s.
  It is bad in 3 of the 10 when u leans away.

A shadow carrying a whole class turns into a cycle vertex of another induced C₅. Relative to that
cycle, u becomes a shadow, so it costs nothing. Taking the minimum over all faces handles that
case.

**Checks** (`strong_slab_test.py`), on all 31 induced C₅'s of the Grötzsch graph with all leans:

* *The inequality:* an adversarial search found max (f − bound) = −0.0002, so no violation.
* *Coverage:* wherever no face and lean gives 1/50, an adversarial search found 50·f ≤ 0.926.
  So the strengthened lemma covers the whole near-tight set of §6. What remains is the central
  region, where there is at least about a 7% margin.

## 8. Grötzsch graph, general weights: towards a computer-assisted proof (steps 1–3)

This section follows the plan of §6 for the general (10-dimensional) Grötzsch case:

1. describe exactly the region the proved lemmas cover;
2. cover the rest with exactly checked cells;
3. use the D₅ symmetry.

Steps 1 and 3 are done. Step 2 has working tools, a cell search and an exact verifier, but
the cell count does not scale, so the general case is **still open**. All scripts are in this
folder.

### Step 1: the exact covered region (`gregions.py`)

**Lemma E (formalised in Lean: `exists_half_le_of_indep` in `../Erdos128/LemmaE.lean`).** Let I be an independent set with
x(I) ≥ 1/2 − δ, where δ = 427/10000. Then f(x) ≤ 1/50.

*Proof.* If x(I) ≥ 1/2, a part of I alone is a half with no edge. Otherwise let
t = 1/2 − x(I) ∈ (0, δ] and R = V ∖ I, so x(R) ≥ 1/2. Take I whole and the fraction
μ = t/x(R) of every class in R. Edges inside I contribute nothing, so
e(y) = μ·e(I, R) + μ²·e(R). Here e(I, R) ≤ x(I)·x(R), and e(R) ≤ x(R)²/4 by the weighted
Mantel inequality (`edgeW_le_sq_div_four` in Lean). So
e(y) ≤ t·x(I) + t²/4 = t/2 − 3t²/4 ≤ 1/50 for 0 ≤ t ≤ 0.0427. ∎

Each region below is an explicit set given by linear and quadratic inequalities in x, and
f ≤ 1/50 is proved on each:

| region | definition | theorem | share of the simplex |
|---|---|---|---|
| EASY | x(I) ≥ 1/2 − δ for one of the 16 maximal independent sets | Lemma E | 95.5% |
| LEMMA | (F) and 3ε\*/100 + ε\*²/50 − B̄ ≥ 0, for one of the 222 (face, leans) | `exists_half_le_strong` (Lean) | 10.5% |
| FOLD | 3q/20 − (45/160)q² − Bad_π ≥ 0 with q = P_i − 2/5, for one of the 1040 (π, i) | `exists_half_fold` (Lean) | 99.66% |

The FOLD inequality uses the quadratic φ(P) = 1/50 − 3/20·(P − 2/5) + (45/160)(P − 2/5)².
It satisfies φ ≥ max(0, 1/50 − 3/20·(P − 2/5)), so it turns the Lean fold lemma into one global
quadratic condition with no side conditions.

The union of the three regions misses only **0.24%** of the simplex, in a central region with
u_i ≤ 0.23, w_i ≤ 0.21 and z ∈ [0.05, 0.24]. Outside the union, an adversarial search finds
max 50·f = **0.926**, so the remainder has a margin of about 7%. These shares come from
200 000 uniform samples; the margin is numerical, not proved.

### Step 3: symmetry

Every weighting has an image under D₅ in F = {u₀ ≥ u₁, u₂, u₃, u₄ and u₁ ≥ u₄}. So it is
enough to cover F, a tenth of the simplex. D₅ permutes coordinates, so it maps boxes to boxes,
and the search drops every box that misses F.

### Step 2: cells (`gbox2.py`, `gsearch.py`, `gverify.py`, `gcoverage.py`)

**Cells.** A cell is a box slice K = {lo ≤ x ≤ hi, Σx = 1}, split at the midpoint of its
widest side. The bounds used on a cell are:

* A linear form is minimised exactly over K by greedy filling.
* Each product x_a·x_b is replaced by a McCormick envelope.
* The concave term −(P·x − 2/5)² is replaced by its chord.

So every certificate check reduces to the exact minimum of a linear form.

**Certificates.** A cell is accepted if one of these holds on all of K:

* EASY: Lemma E for one set I;
* LEMMA: (F) holds and every bracket β_u is ≥ 0. Here 3ε\*/100 + ε\*²/50 − B̄ = Σ_{u∈U} x_u·β_u(x)
  with every β_u linear, which handles the zero-margin faces x_U = 0 exactly.
* FOLD: the global quadratic condition above;
* HALF: an explicit half (S, p), whose edge weight is a quadratic in x;
* ST: an explicit half "S whole, the same fraction μ of each class of T". Its edge weight is
  convex in μ, so it is bounded at the two ends of the range of μ.

**Exact check.** `gsearch.py` screens cells in floating point and writes the subdivision tree.
`gverify.py` replays the tree in exact rational arithmetic and re-checks every leaf. One subtle
point: when the two McCormick envelopes tie at the centre of a cell, both programs use their
average. Without this rule, rounding made the float and exact programs pick different bounds,
and the exact check rejected 5 leaves.

**Results.** Every tree below was verified exactly with **0 failures**. Gaps are the leaves
still uncertified at the depth limit. `gcoverage.py` measures the certified share of the
simplex with 100 000 uniform samples.

| depth limit | nodes | certified share of the simplex | largest 50·f at sampled gap points |
|---|---|---|---|
| 34 | 17 701 | 18.9% | 0.64 |
| 38 | 85 037 | 30.3% | 0.71 |
| 42 | 465 069 | 51.9% | 0.71 |

Each 4 extra levels cost about 5× the nodes and shrink the gap by only a factor of about 0.7.
At that rate, a complete certificate would need on the order of 10¹³ nodes.

**Why it does not close.** The cells fail at the *interfaces*, not at the near-tight set:

* EASY, FOLD and the halves each cover every point of a gap box. They have large margins
  there (f ≤ 0.36/50 in the boxes we inspected), but each covers only part of the box.
* Near the hyperplanes x(I) = 1/2 − δ, axis-parallel boxes must become small before a single
  certificate covers a whole box. This is the bulk of the gap: at sampled gap points the
  median of f is 0.
* An LP that mixes the linearised certificates does not help. By Farkas' lemma, mixing linear
  bounds is exactly as strong as covering by their union, and the McCormick and chord bounds
  lose too much at width 0.03–0.06.
* In 10 dimensions, covering a 9-dimensional interface needs about (1/w)⁹ cells of width w.

Earlier attempts were worse:

* With simplices and Bernstein coefficients (`gcert_float.py`), the estimated tree had 10¹⁰ to
  10¹² leaves.
* Longest-edge bisection makes thin cells: a depth-30 cell has 1/1000 of the volume of a
  well-shaped cell of the same diameter.

**What would be needed.**

* Handle EASY by cutting along its hyperplanes, with polytope cells, instead of covering it
  with boxes. The rest of the problem then lives in P_δ = {x(I) < 1/2 − δ for every I}, which
  is 4.5% of the simplex, and there 50·f ≥ 0.09 on every sample.
* Use a family of halves that varies smoothly with x, so that no feasibility switch occurs
  inside a cell.
* Or find a structural reduction of the dimension before any cell computation, as §5 already
  suggested.

## 9. Polytope cells: cutting along the Lemma E hyperplanes (option 1)

`gpoly.py`, `gsearch2.py`, `gverify2.py`; coverage with `gcoverage.py --pdelta`.

**Lemma E** (formalised in Lean as `exists_half_le_of_indep` and `grotzsch_lemmaE` in
`../Erdos128/LemmaE.lean`). Let δ = 427/10000. If some independent set I has
x(I) ≥ 1/2 − δ, then f(x) ≤ 1/50.

*Proof.*
1. Put t = 1/2 − x(I) ∈ [0, δ] (if x(I) ≥ 1/2, take a half inside I: it spans no edge).
2. Take the half y = x on I, plus the fraction μ = t / x(R) of every other class, where R is
   the complement of I.
3. Edges inside I are absent. So e(y) = μ·e(I, R) + μ²·e(R).
4. Every vertex of R has its neighbours in I inside an independent set, so
   μ·e(I, R) ≤ μ·x(R)·x(I) = t·x(I).
5. By weighted Mantel, e(R) ≤ x(R)²/4, so μ²·e(R) ≤ t²/4. The Lean proof of weighted Mantel
   (`edgeW_le_sq_div_four`): with d(v) = x(N(v)) and E = Σ x_v d(v) = 2e(x), the two ends of an
   edge have disjoint neighbourhoods, so d(u) + d(v) ≤ Σx; symmetrising gives
   Σ x_v d(v)² ≤ (Σx)·E/2, and Cauchy–Schwarz gives E² ≤ (Σx)·Σ x_v d(v)². Hence E ≤ (Σx)²/2.
6. Hence e(y) ≤ t(1/2 − t) + t²/4 = t/2 − 3t²/4. This is ≤ 1/50 for t ≤ δ. ∎

So only P_δ ∩ F needs a certificate, where P_δ = {x(I) ≤ 1/2 − δ for the 16 maximal
independent sets I} (4.5% of the simplex) and F is the D₅ fundamental domain.

**Cells.** A cell is K' = B ∩ {Σx = 1} ∩ {x(I) ≤ 1/2 − δ} ∩ F ∩ {cuts}, for a dyadic box B.
* Linear bounds over K' are Lagrangian: min a·x ≥ greedy_min(a + Σλ_k g_k) − Σλ_k c_k for any
  λ ≥ 0. The search finds λ by an LP; the verifier rounds λ to rationals (dyadic 2⁻⁴⁰, and
  also the nearest fraction with denominator ≤ 2¹⁶, because some optima lie exactly on a cut)
  and evaluates the bound in exact arithmetic.
* Empty cells are proved empty by Farkas multipliers.
* The certificates are LEMMA, FOLD, HALF and ST from §8, with every linear bound taken over K'.
* New: **ORDER(π)**, the half filled greedily along a vertex order π. On the piece
  x(v₁..v_{k−1}) ≤ 1/2 ≤ x(v₁..v_k) it is the half ({v₁..v_{k−1}}, v_k), which is feasible on
  the whole piece. The pieces cover the cell, and each piece gets its own HALF bound.
* New: **'H' nodes** cut a cell along x(S) = 1/2, at the middle breakpoint of the best order.
  They are used only in cells of width ≤ 1/8.

**Results.** Coordinate splits only (no ORDER, no cuts); every leaf checked exactly with
0 failures, after the rounding fix above.

| depth | nodes | gap leaves | certified share of the simplex | certified share of P_δ |
|---|---|---|---|---|
| 30 | 1 919 | 367 | 17.1% | 0.26% |
| 34 | 6 545 | 1 122 | 38.6% | 1.26% |
| 38 | 25 563 | 6 604 | 55.0% | 2.03% |

(The box tree of §8 needed 465 069 nodes for 51.9% of the simplex.) Outside P_δ the
polytope cells are cheap, but inside P_δ they barely make progress.

**Pointwise everything works.** At 1 826 sampled points of P_δ ∩ F, each point is certified
by a single certificate:
* LEMMA at 61% of the points, FOLD at 34%, a HALF (S, p) at the rest;
* the best HALF or ST alone has value ≤ 0.772/50 at every point.

So the gap is only the loss from bounding a certificate over a whole cell.

**Where the loss is.** At depth 44 a cell in P_δ has coordinate widths about 1/16 but ℓ1
diameter about 0.5. Then x(S) varies by about 0.3 inside the cell, and no fixed half (S, p) or
(S, T) is feasible on all of it. When a candidate is feasible, its McCormick bound is often
fine (50·bound 0.39 or 0.78 in the cells inspected).

Refining a volume-weighted sample of 60 depth-38 gap leaves (1 905 sample points of P_δ):

| rule | extra levels | nodes | gap leaves left | share of the sampled volume certified |
|---|---|---|---|---|
| halve widest side | +6 | 5 540 | 2 176 | 2.5% |
| halve widest tightened side | +6 | 5 532 | 2 172 | 2.6% |
| widest Lagrangian range | +6 | 6 290 | 2 444 | 2.7% |
| + ORDER | +6 | 4 568 | 1 348 | 14.2% |
| + ORDER + 'H' cuts | +6 | 1 982 | 487 | 29.1% |
| + ORDER + 'H' cuts | +10 | 13 366 | 4 335 | 34.4% |

ORDER and the cuts help by a factor of about 10 in certified share per node. But from +6 to
+10 the gap leaves still grow by ×9 while the certified share grows only from 29% to 34%. In
the remaining pieces the best order's half has true value above 1/50 at some vertices (up to
1.56/50): one order per cell is still too rigid, and the cells are still too wide for any
single half.

**Full refinement with ORDER and cuts.** `gsearch2.py --refine` continued every gap leaf of the
depth-38 tree by two levels (30 min on 4 cores). `gverify2.py` checked every leaf exactly,
including the ORDER pieces and the 'H' cuts: 0 failures.

| tree | nodes | gap leaves | certified share of the simplex | certified share of P_δ |
|---|---|---|---|---|
| depth 38, coordinate splits | 25 563 | 6 604 | 55.0% | 2.0% |
| + 2 levels with ORDER and 'H' cuts | 47 801 | 6 831 | 86.0% | 21.8% |
| + 6 levels with ORDER and 'H' cuts | 119 345 | 15 600 | 92.9% | 38.7% |

Both trees were checked exactly with 0 failures; the +6 tree took 95 min to search and 4 min
to verify. At the sampled gap points the largest value of 50·f is 0.78.

From +2 to +6 the uncovered share of P_δ fell from 78% to 61% (factor 0.78) while the gap
leaves grew ×2.3. If that rate held, a complete certificate would be out of reach. It may
not hold: in the cells inspected, a certificate starts to work once the cell width is about
0.03, so the rate should improve as the cells approach that width (depth about 50–55). The
next refinements measure this.
