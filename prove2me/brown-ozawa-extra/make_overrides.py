#!/usr/bin/env python3
"""Write overrides.json (titles and statements) for the brown-ozawa-extra package."""
import json
BOOK = r"N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008"
CREDIT = "Lean proof by Rasmus Østergaard, with assistance from ChatGPT."
def cite(loc): return f"\n\nSource: {BOOK}, {loc}. {CREDIT}"
L268, L337, L41 = "Theorem 2.6.8 (Følner condition implies approximation by positive definite functions)", "Proposition 3.3.7 (universal property of the maximal tensor product)", "Section 4.1 (the canonical conditional expectation on a discrete crossed product)"
GRP = r"Let $G$ be a group (no topology; a discrete group)."
FOL = r"$G$ satisfies the (one-sided) Følner condition `Folner G`: for every finite $E \subseteq G$ and $\varepsilon > 0$ there is a nonempty finite $F \subseteq G$ with $|F \setminus gF| < \varepsilon |F|$ for all $g \in E$."
PD = r"`PositiveDefinite u` means that for every $n$ and $g_1, \dots, g_n \in G$ the matrix $\bigl(u(g_i^{-1} g_j)\bigr)_{i,j}$ is positive semidefinite."
TEN = r"Let $A, B, C, D$ be (possibly non-unital) C\*-algebras in one universe, and let $j : A \odot B \to D$ be a \*-homomorphism from the algebraic tensor product."
MAXC = r"`IsMaxCompletion j` means: $j$ has dense range, and for every $x \in A \odot B$, $\|j(x)\|$ is the least upper bound of $\{\|\rho(x)\|\}$ over all \*-homomorphisms $\rho$ from $A \odot B$ into C\*-algebras (of the same universe), i.e. $\|j(x)\|$ is the maximal C\*-norm $\|x\|_{\max}$ and $D$ is $A \otimes_{\max} B$."
CP = r"Let $G$ be a group acting on a unital C\*-algebra $A$ by ring automorphisms (`MulSemiringAction`), and let $A[G]$ be the skew group ring (`SkewMonoidAlgebra A G`), i.e. the finite sums $\sum_g a_g u_g$ with $u_g a = (g \cdot a) u_g$. Here $x^\dagger$ (`adj x`) is $\sum_g g \cdot a_{g^{-1}}^* \, u_g$, and $E(x)$ (`expect x`) is the coefficient $a_1$ of $x$ at the identity."
HS = r"Assume the action commutes with the star: $(g \cdot a)^* = g \cdot a^*$ for all $g, a$."
ORD = r"$A$ carries its C\*-algebra order (`StarOrderedRing`)."
FM = r"`M : FourierModel G A B` is an abstract completion of $A[G]$: a C\*-algebra $B$, a dense-range ring homomorphism $j : A[G] \to B$ with $j(x^\dagger) = j(x)^*$, and continuous linear maps $c_g : B \to A$ (Fourier coefficients) with $c_g(j(x)) = a_g$, the $g$-th coefficient of $x$. Then $E := c_1 : B \to A$. Nothing is assumed about positivity or faithfulness of $E$."
th = {
 'BrownOzawa268.positive': ("The overlap function of a finite set is positive definite",
   GRP + r" For a finite $F \subseteq G$ let $\varphi_F(g) = |F \cap gF| / |F|$ (`overlap F`). Then $\varphi_F$ is positive definite. " + PD
   + "\n\n_Role:_ the positive definite functions in " + L268 + ".", "Theorem 2.6.8"),
 'BrownOzawa268.approximate': ("Følner sets give finitely supported positive definite approximations",
   GRP + " Assume " + FOL + r" Then for every finite $E \subseteq G$ and $\varepsilon > 0$ there is $u : G \to \mathbb{C}$ with $u(1) = 1$, finite support, $u$ positive definite, and $|u(g) - 1| < \varepsilon$ for all $g \in E$. " + PD
   + "\n\n_Role:_ the quantitative form of " + L268 + ".", "Theorem 2.6.8"),
 'BrownOzawa268.folner_to_positive_definite': ("Følner implies a sequence of positive definite functions tending to 1 (countable groups)",
   r"Let $G$ be a countable group satisfying the Følner condition. " + FOL + r" Then there are $u_n : G \to \mathbb{C}$ ($n \in \mathbb{N}$), each with $u_n(1) = 1$, finite support and positive definite, such that $u_n(g) \to 1$ for every $g \in G$. " + PD
   + "\n\n_Role:_ " + L268 + ", sequence form.", "Theorem 2.6.8"),
 'BrownOzawa268.folner_to_net': ("Følner implies a net of positive definite functions tending to 1",
   GRP + " Assume " + FOL + r" Then there is a net $(u_i)$, indexed by pairs (finite subset of $G$, $n \in \mathbb{N}$) ordered coordinatewise, with each $u_i(1) = 1$, $u_i$ finitely supported and positive definite, and $u_i(g) \to 1$ for every $g \in G$. " + PD
   + "\n\n_Role:_ " + L268 + ", for arbitrary discrete groups.", "Theorem 2.6.8"),
 'BrownOzawa337.universal': ("Universal property of the maximal tensor product",
   TEN + " Assume `IsMaxCompletion j`. Here " + MAXC + r" Then every \*-homomorphism $\pi : A \odot B \to C$ extends uniquely: there is exactly one \*-homomorphism $\psi : D \to C$ with $\psi \circ j = \pi$."
   + "\n\n_Role:_ " + L337 + ".", "Proposition 3.3.7"),
 'BrownOzawa337.characterization': ("The extension property characterises the maximal completion",
   TEN + r" Assume $j$ has dense range. Then `IsMaxCompletion j` holds if and only if every \*-homomorphism $\pi$ from $A \odot B$ into a C\*-algebra $E$ (same universe) has exactly one \*-homomorphic extension $\psi : D \to E$ with $\psi \circ j = \pi$. " + MAXC
   + "\n\n_Role:_ converse of " + L337 + ".", "Proposition 3.3.7"),
 'BrownOzawa337.commuting': ("Commuting *-homomorphisms extend to the maximal tensor product",
   TEN + " Assume `IsMaxCompletion j`. Here " + MAXC + r" Let $\alpha : A \to C$ and $\beta : B \to C$ be \*-homomorphisms with commuting ranges. Then there is exactly one \*-homomorphism $\psi : D \to C$ with $\psi(j(a \otimes b)) = \alpha(a)\beta(b)$ for all $a, b$."
   + "\n\n_Role:_ " + L337 + ", in the form for pairs of commuting maps.", "Proposition 3.3.7"),
 'BrownOzawa41.involution': ("The crossed-product adjoint is an involution",
   CP + " " + HS + r" Then $(x^\dagger)^\dagger = x$ for every $x \in A[G]$." + "\n\n_Role:_ part of the \\*-algebra structure in " + L41 + ".", "Section 4.1"),
 'BrownOzawa41.reverse_mul': ("The crossed-product adjoint reverses products",
   CP + " " + HS + r" Then $(xy)^\dagger = y^\dagger x^\dagger$ for all $x, y \in A[G]$." + "\n\n_Role:_ part of the \\*-algebra structure in " + L41 + ".", "Section 4.1"),
 'BrownOzawa41.bimodule': ("The expectation is A-bimodular on the skew group ring",
   CP + r" For $x \in A[G]$ and $a, b \in A$: $E(a u_1 \cdot x \cdot b u_1) = a\, E(x)\, b$." + "\n\n_Role:_ " + L41 + ".", "Section 4.1"),
 'BrownOzawa41.recover': ("Fourier coefficients from the expectation",
   CP + r" For $x \in A[G]$ and $g \in G$: $E(x \cdot u_{g^{-1}}) = a_g$, the $g$-th coefficient of $x$." + "\n\n_Role:_ " + L41 + ".", "Section 4.1"),
 'BrownOzawa41.parseval': ("Parseval formula for the expectation",
   CP + r" For $x = \sum a_g u_g$ and $y = \sum b_g u_g$ in $A[G]$: $E(x y^\dagger) = \sum_{g} a_g b_g^*$ (sum over the support of $x$)." + "\n\n_Role:_ " + L41 + ".", "Section 4.1"),
 'BrownOzawa41.faithful': ("The expectation is faithful on the skew group ring",
   CP + " " + ORD + r" For $x \in A[G]$: $E(x x^\dagger) = 0$ if and only if $x = 0$." + "\n\n_Role:_ " + L41 + ".", "Section 4.1"),
 'BrownOzawa41.FourierModel.bimodular': ("The expectation on a completion is A-bimodular",
   CP + " " + FM + r" For $x \in B$ and $a, b \in A$: $E(j(a u_1)\, x\, j(b u_1)) = a\, E(x)\, b$." + "\n\n_Role:_ " + L41 + ".", "Section 4.1"),
 'BrownOzawa41.FourierModel.faithful_iff': ("Faithful expectation iff Fourier coefficients determine elements",
   CP + " " + FM + " " + ORD + r" Then $E$ is faithful ($E(x^* x) = 0 \Rightarrow x = 0$ for $x \in B$) if and only if an element $x \in B$ with $c_g(x) = 0$ for all $g$ is $0$." + "\n\n_Role:_ " + L41 + ".", "Section 4.1"),
 'BrownOzawa41.FourierModel.positive': ("The expectation on a completion is positive",
   CP + " " + FM + r" Give $A$ and $B$ their C\*-algebra orders. If $x \in B$ and $x \ge 0$, then $E(x) \ge 0$." + "\n\n_Role:_ " + L41 + ".", "Section 4.1"),
 'BrownOzawa41.FourierModel.unital': ("The expectation on a completion is unital",
   CP + " " + FM + r" Then $E(1) = 1$." + "\n\n_Role:_ " + L41 + ".", "Section 4.1"),
 'BrownOzawa41.FourierModel.norm_coeff_le': ("Fourier coefficients are contractive",
   CP + " " + FM + r" Give $A$ and $B$ their C\*-algebra orders. Then $\|c_g(x)\| \le \|x\|$ for every $x \in B$ and $g \in G$; in particular $E$ is contractive." + "\n\n_Role:_ " + L41 + ".", "Section 4.1"),
}
defs = {
 'BrownOzawa_BrownOzawa268': ("Følner condition, positive definite functions and overlap functions", GRP + r" `tr g F` is the translate $gF$ of a finite set $F$. " + FOL + " " + PD + r" `overlap F g` is $|F \cap gF| / |F|$." + cite(L268)),
 'BrownOzawa_BrownOzawa337': ("Maximal tensor product completion", TEN + r" `values x` is the set of norms $\|\rho(x)\|$ over all \*-homomorphisms $\rho$ from $A \odot B$ into C\*-algebras. " + MAXC + cite(L337)),
 'BrownOzawa_BrownOzawa41': ("Skew group ring adjoint, expectation and Fourier models", CP + " " + FM + " The bundle also contains the simp lemmas `adj_coeff`, `adj_add`, `adj_single`, `FourierModel.eval` and `FourierModel.retract`." + cite(L41)),
}
out = {'theorems': {k: {'title': t, 'statement': s + cite(loc)} for k, (t, s, loc) in th.items()},
       'definitions': {k: {'title': t, 'statement': s} for k, (t, s) in defs.items()}}
json.dump(out, open('overrides.json', 'w'), indent=1, ensure_ascii=False)
