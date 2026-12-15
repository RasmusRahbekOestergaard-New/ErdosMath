#!/usr/bin/env python3
"""Write overrides.json for the brown-ozawa-517 package."""
import json
BOOK = r"N. P. Brown and N. Ozawa, *C\*-Algebras and Finite-Dimensional Approximations*, Graduate Studies in Mathematics 88, AMS, 2008"
SCOPE = (r"This covers the amenable-action part of Theorem 5.1.7: a discrete group acts amenably on some compact Hausdorff space if and only if it acts amenably on its Stone–Čech compactification $\beta G$, "
         r"together with an equivalent criterion stated on $G$ itself. The clauses of Theorem 5.1.7 about exactness of C\*-algebras are not formalised here.")
CITE = f"\n\nSource: {BOOK}, Theorem 5.1.7 (amenable-action conditions only). Lean proof by Rasmus Østergaard, with assistance from ChatGPT."
PROB = r"$\mathrm{Prob}(G)$ is the set of probability vectors in $\ell^1(G)$ with the $\ell^1$ metric, and $s.\mu$ is the left translate $(s.\mu)(t) = \mu(s^{-1} t)$."
AA = (r"`AmenableAction G X` (for a group $G$ acting on a topological space $X$): for every finite $F \subseteq G$ and $\varepsilon > 0$ there is a norm-continuous $m : X \to \mathrm{Prob}(G)$ with "
      r"$\|m(s \cdot x) - s.m(x)\|_1 < \varepsilon$ for all $s \in F$ and all $x \in X$. " + PROB)
HC = r"`HasCompactAmenableAction G`: $G$ acts by homeomorphisms on some nonempty compact Hausdorff space $Y$ (in the same universe as $G$) with `AmenableAction G Y`."
CR = (r"`CompactRangeApprox G`: for every finite $F \subseteq G$ and $\varepsilon > 0$ there are $m : G \to \mathrm{Prob}(G)$ and a compact $K \subseteq \mathrm{Prob}(G)$ with $m(G) \subseteq K$ and "
      r"$\|m(st) - s.m(t)\|_1 < \varepsilon$ for all $s \in F$, $t \in G$.")
BETA = r"Give $G$ the discrete topology; $G$ acts on $\beta G$ by the continuous extensions of left translation."
th = {
 'BrownOzawa517.pullback': ("Amenable actions pull back along equivariant maps",
   r"Let $G$ act on topological spaces $X$ and $Y$, and let $f : X \to Y$ be continuous and $G$-equivariant. If `AmenableAction G Y`, then `AmenableAction G X`. " + AA),
 'BrownOzawa517.orbit_extension': ("Orbit maps extend uniquely to the Stone–Čech compactification",
   BETA + r" Let $X$ be compact Hausdorff with $G$ acting by homeomorphisms, and $x \in X$. Then there is exactly one continuous $f : \beta G \to X$ with $f(t) = t \cdot x$ for $t \in G$ and $f(s \cdot p) = s \cdot f(p)$ for all $s \in G$, $p \in \beta G$."),
 'BrownOzawa517.amenable_beta_of_compact': ("An amenable action on a compact space gives one on the Stone–Čech compactification",
   BETA + r" Let $X$ be compact Hausdorff with $G$ acting by homeomorphisms and $x \in X$. If `AmenableAction G X`, then `AmenableAction G (βG)`. " + AA),
 'BrownOzawa517.compact_iff_beta': ("Amenable on some compact space iff amenable on the Stone–Čech compactification",
   BETA + r" Then `HasCompactAmenableAction G` holds if and only if `AmenableAction G (βG)`. " + HC + " " + AA),
 'BrownOzawa517.beta_iff_approx': ("Amenable action on the Stone–Čech compactification iff compact-range approximation",
   BETA + r" Then `AmenableAction G (βG)` holds if and only if `CompactRangeApprox G`. " + CR + " " + AA),
 'BrownOzawa517.compact_iff_approx': ("Amenable action on a compact space iff compact-range approximation",
   r"For every group $G$: `HasCompactAmenableAction G` holds if and only if `CompactRangeApprox G` (a condition on $G$ alone, with no compactification). " + HC + " " + CR + " " + AA),
}
out = {'theorems': {k: {'title': t, 'statement': s + "\n\n_Role:_ " + SCOPE + CITE} for k, (t, s) in th.items()},
  'definitions': {'BrownOzawa_BrownOzawa517': {'title': 'Amenable actions of discrete groups', 'statement':
   PROB + " " + AA + " " + HC + " " + CR + r" `left s` is the extension of left translation by $s$ to $\beta G$, and `betaAction` (scoped) is the resulting action." + "\n\n" + SCOPE + CITE}}}
json.dump(out, open('overrides.json', 'w'), indent=1, ensure_ascii=False)
