#!/usr/bin/env python3
"""Write overrides.json for the brown-ozawa-419 package."""
import json
BOOK = r"N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008"
CITE = f"\n\nSource: {BOOK}, Proposition 4.1.9 (the canonical conditional expectation on a reduced crossed product). Lean proof by Rasmus Østergaard, with assistance from ChatGPT."
SET = (r"Let $G$ be a group acting on a unital C\*-algebra $A$ by ring automorphisms commuting with scalars and with the star (`StarAction`), "
       r"and let $\rho : A \to B(H)$ be a unital \*-representation on a Hilbert space $H$. On $K = \ell^2(G, H)$, let $\tilde\rho(a)$ act by $(\tilde\rho(a)\xi)(i) = \rho(i^{-1} \cdot a)\,\xi(i)$ and $\lambda_g$ by $(\lambda_g \xi)(i) = \xi(g^{-1} i)$. "
       r"The reduced crossed product `Cross ρ G` is the norm closure of the image of the skew group ring $A[G]$ under $\sum_g a_g u_g \mapsto \sum_g \tilde\rho(a_g)\lambda_g$ (`embed`), a C\*-subalgebra of $B(K)$.")
INJ = r" Assume $\rho$ is injective (faithful). Then `fourier ρ hρ g : Cross ρ G → A` is the continuous linear map with $\rho(\mathrm{fourier}_g(T)) = $ the $(1, g^{-1})$ block of $T$, so that $\mathrm{fourier}_g(\mathrm{embed}(x))$ is the $g$-th coefficient of $x$, and the expectation $E = \mathrm{fourier}_1$ (`expectation`). $u_g$ (`unitaryAt`) is the image of $1 \cdot u_g$."
th = {
 'BrownOzawa41.Regular.proposition419': ("Proposition 4.1.9: the canonical expectation on the reduced crossed product",
   SET + r" Assume $\rho$ is injective. Give `Cross ρ G` its C\*-algebra order. Then there is exactly one completely positive map $E : A \rtimes_r G \to A$ with $E(\mathrm{embed}(x)) = x_1$ (the coefficient at the identity) for every $x \in A[G]$, and this $E$ satisfies: $E(1) = 1$; $E(a) = a$ for $a \in A$ (via the inclusion `incl`); $E(a x b) = a E(x) b$ for $a, b \in A$; $\|E(x)\| \le \|x\|$; $E(x^* x) = 0 \iff x = 0$ (faithful); and $E(u_g x u_g^*) = g \cdot E(x)$ (equivariant).", ),
 'BrownOzawa41.Regular.faithful': ("The canonical expectation on the reduced crossed product is faithful",
   SET + INJ + r" With $A$ ordered as a C\*-algebra: for $T \in A \rtimes_r G$, $E(T^* T) = 0$ if and only if $T = 0$.",),
 'BrownOzawa41.Regular.separates': ("Fourier coefficients separate points of the reduced crossed product",
   SET + INJ + r" If $T \in A \rtimes_r G$ and $\mathrm{fourier}_g(T) = 0$ for all $g \in G$, then $T = 0$.",),
 'BrownOzawa41.Regular.equivariant': ("The canonical expectation is G-equivariant",
   SET + INJ + r" For $x \in A \rtimes_r G$ and $g \in G$: $E(u_g x u_g^*) = g \cdot E(x)$.",),
 'BrownOzawa41.Regular.recovery': ("Fourier coefficients from the canonical expectation",
   SET + INJ + r" For $x \in A \rtimes_r G$ and $g \in G$: $E(x u_g^*) = \mathrm{fourier}_g(x)$.",),
 'BrownOzawa41.Regular.expectation_star': ("The canonical expectation preserves the star",
   SET + INJ + r" For $x \in A \rtimes_r G$: $E(x^*) = E(x)^*$.",),
 'BrownOzawa41.MatrixTest.amplify': ("A positive, bimodular, self-adjoint map is completely positive",
   r"Let $A, B$ be unital C\*-algebras with their C\*-orders, $E : B \to A$ continuous linear and $\iota : A \to B$ star-preserving, with $E(b^*) = E(b)^*$, $E(b) \ge 0$ for $b \ge 0$, and $E(\iota(a)\, b\, \iota(c)) = a E(b) c$ for all $a, c \in A$, $b \in B$. Then for every finite index type $n$ and every positive $M \in M_n(B)$ (as a C\*-matrix), the matrix $(E(M_{ij}))_{ij}$ is positive in $M_n(A)$; i.e. $E$ is completely positive." + "\n\n_Role:_ the complete positivity step in Proposition 4.1.9.",),
}
out = {'theorems': {k: {'title': v[0], 'statement': v[1] + ('' if '_Role' in v[1] else "\n\n_Role:_ Proposition 4.1.9.") + CITE} for k, v in th.items()},
  'definitions': {'BrownOzawa_BrownOzawa419': {'title': 'The reduced crossed product in the regular representation',
   'statement': SET + INJ + " The bundle also builds `concrete`, the reduced crossed product as a `FourierModel` (see `BrownOzawa_BrownOzawa41`), the inclusion `incl : A → Cross ρ G`, and supporting lemmas (`adjoint`, `dense`, `block_embed`, `in_range`, `fourier_embed`, ...)." + CITE}}}
json.dump(out, open('overrides.json', 'w'), indent=1, ensure_ascii=False)
