#!/usr/bin/env python3
"""Write upload_manifest.json for the complex-analysis package (run cut.py first)."""
import json, os
here = os.path.dirname(os.path.abspath(__file__)); S = os.path.join(here, 'staged')
ENV = '0df444a360eaa60ab8c11dca51a86af692955474'
NS = 'ComplexAnalysisExtra'
TAGS = ['complex-analysis']
def repo(fn): return (f'Lean source: `ComplexAnalysis/ComplexAnalysis/{fn}` in the ErdosMath repository '
        '(Rasmus Østergaard, written with Claude). Uses only Mathlib and the axioms propext, Classical.choice, Quot.sound.')
def read(p): return open(os.path.join(S, p), encoding='utf-8').read()
ITEMS = [
 dict(name='casorati_weierstrass', title='Casorati–Weierstrass theorem',
  source='F. Casorati (1868), K. Weierstrass (1876); see L. V. Ahlfors, Complex Analysis, 3rd ed., Ch. 4, §3.3',
  nl=r"Let $f$ be holomorphic on a punctured neighbourhood of $c \in \mathbb{C}$ and suppose $f$ is not meromorphic at $c$, "
     r"i.e. $c$ is an essential singularity. Then for every neighbourhood $U$ of $c$ the image $f(U \setminus \{c\})$ is dense in $\mathbb{C}$.",
  expl=r"Suppose $f(U\setminus\{c\})$ misses a disc $B(w,\varepsilon)$. Shrink $U$ to a disc $B(c,r)$ on which $f$ is holomorphic away from $c$. "
       r"Then $h = 1/(f - w)$ is holomorphic on $B(c,r)\setminus\{c\}$ and bounded by $1/\varepsilon$, so by Riemann's removable singularity theorem "
       r"(Mathlib's `differentiableOn_update_limUnder_of_bddAbove`) it extends to a function $H$ analytic at $c$. "
       r"Hence $w + H^{-1}$ is meromorphic at $c$, and it agrees with $f$ on a punctured neighbourhood of $c$, so $f$ is meromorphic at $c$: a contradiction."),
 dict(name='dense_range_of_ne', title='A non-constant entire function has dense image',
  source='Classical corollary of Liouville\'s theorem',
  nl=r"If $f : \mathbb{C} \to \mathbb{C}$ is entire and not constant, then $f(\mathbb{C})$ is dense in $\mathbb{C}$.",
  expl=r"If $f(\mathbb{C})$ misses a disc $B(w,\varepsilon)$, then $1/(f - w)$ is entire and bounded by $1/\varepsilon$, so it is constant by Liouville's theorem "
       r"(Mathlib's `Differentiable.apply_eq_apply_of_bounded`), and therefore so is $f = w + (1/(f-w))^{-1}$."),
 dict(name='polynomial_eval_injective', title='Injective complex polynomials have degree one',
  source='Classical',
  nl=r"If $p \in \mathbb{C}[X]$ and $z \mapsto p(z)$ is injective on $\mathbb{C}$, then $p(z) = az + b$ for some $a \neq 0$.",
  expl=r"Put $q = p - p(0)$. Since $p$ is injective, $0$ is the only root of $q$, and $q \ne 0$. As $\mathbb{C}$ is algebraically closed, $q$ splits, "
       r"so $q = a X^m$ with $a$ the leading coefficient and $m = \deg q$. $m = 0$ would make $p$ constant. If $m \ge 2$, the primitive $m$-th root of unity "
       r"$\zeta = e^{2\pi i/m} \ne 1$ has $p(\zeta) = a + p(0) = p(1)$, contradicting injectivity. So $m = 1$."),
 dict(name='injective_entire_iff_affine', title='Injective entire functions are affine',
  source='Classical; see e.g. J. B. Conway, Functions of One Complex Variable I, Ch. V, §1, Exercise',
  nl=r"An entire function $f : \mathbb{C} \to \mathbb{C}$ is injective if and only if $f(z) = az + b$ for some $a, b \in \mathbb{C}$ with $a \neq 0$. "
     r"In other words, the injective entire functions (equivalently, the biholomorphic self-maps of $\mathbb{C}$) are exactly the non-constant affine maps.",
  expl=r"The converse direction is immediate. For the main direction, an injective entire $f$ is not constant, so it is an open map (Mathlib's open mapping theorem). "
       r"Let $g(w) = f(1/w)$, holomorphic on $\mathbb{C}\setminus\{0\}$. If $g$ were not meromorphic at $0$, then by "
       r"Casorati–Weierstrass (`ComplexAnalysisExtra.casorati_weierstrass`) the set $g(B(0,1)\setminus\{0\}) = f(\{|z|>1\})$ would be dense, so it would meet the non-empty open set $f(B(0,1))$, "
       r"giving $f(z) = f(z')$ with $|z| < 1 < |z'|$, contrary to injectivity. So $g$ is meromorphic at $0$: $w^n g(w)$ is analytic, hence bounded near $0$, "
       r"which gives $|f(z)| \le M|z|^n$ for large $|z|$; together with a bound on a closed disc, $|f(z)| \le C(1+|z|)^n$ everywhere. "
       r"By Liouville's theorem with polynomial growth (proved inside the solution from Cauchy's estimates and the Taylor expansion of an entire function; "
       r"the same statement is on Prove2Me as `GlobalTheory.entire_exists_polynomial_of_poly_bound`) $f$ is a polynomial, and an "
       r"injective polynomial has degree one (`ComplexAnalysisExtra.polynomial_eval_injective`)."),
 dict(name='holomorphic_implies_everything', title='Holomorphic implies analytic, smooth, with convergent Taylor series',
  source='Cauchy–Goursat theory; Mathlib (Analysis.Complex.CauchyIntegral, Analysis.Complex.TaylorSeries)',
  nl=r"Let $f$ be complex differentiable on an open set $U \subseteq \mathbb{C}$. Then $f$ is analytic at every point of $U$, it is infinitely differentiable on $U$, "
     r"every derivative $f^{(n)}$ is again holomorphic on $U$, and on every disc $B(c,r) \subseteq U$ it is the sum of its Taylor series: "
     r"$f(z) = \sum_{n\ge0} \frac{f^{(n)}(c)}{n!}(z-c)^n$ for $z \in B(c,r)$."
     "\n\n_Role:_ the classical slogan that one complex derivative gives all of them. These facts are in Mathlib; this item collects them into one statement.",
  expl=r"Each conjunct is a Mathlib theorem: `DifferentiableOn.analyticOnNhd` (via the Cauchy integral formula), `DifferentiableOn.contDiffOn`, "
       r"`AnalyticOnNhd.iterated_deriv` for the derivatives, and `Complex.hasSum_taylorSeries_on_ball` for the Taylor expansion on a disc."),
 dict(name='schwarz_pick', file='Classical.lean', title='Schwarz–Pick lemma',
  source='G. Pick (1915); see L. V. Ahlfors, Conformal Invariants, Ch. 1',
  nl=r"Let $f$ be holomorphic on the unit disc $\mathbb{D}$ with $f(\mathbb{D}) \subseteq \mathbb{D}$. Then for all $z, w \in \mathbb{D}$, "
     r"$$\left|\frac{f(z) - f(w)}{1 - \overline{f(w)}\,f(z)}\right| \le \left|\frac{z - w}{1 - \bar w z}\right|,$$ "
     r"i.e. $f$ does not increase the pseudo-hyperbolic distance.",
  expl=r"For $|a| < 1$ let $\varphi_a(z) = (z - a)/(1 - \bar a z)$. The identity $|1 - \bar a z|^2 - |z - a|^2 = (1 - |a|^2)(1 - |z|^2)$ shows that $\varphi_a$ maps $\mathbb{D}$ into itself, "
       r"and a direct computation gives $\varphi_{-a}(\varphi_a(z)) = z$. Then $g = \varphi_{f(w)} \circ f \circ \varphi_{-w}$ is a holomorphic self-map of $\mathbb{D}$ with $g(0) = 0$, "
       r"so the Schwarz lemma (Mathlib's `norm_le_norm_of_mapsTo_ball`) gives $|g(u)| \le |u|$. Taking $u = \varphi_w(z)$ gives $g(u) = \varphi_{f(w)}(f(z))$, which is the claim."),
 dict(name='eqOn_id_of_two_fixed_points', file='Classical.lean', title='A self-map of the disc with two fixed points is the identity',
  source='Classical consequence of the Schwarz lemma',
  nl=r"Let $f$ be holomorphic on the unit disc $\mathbb{D}$ with $f(\mathbb{D}) \subseteq \mathbb{D}$. If $f(a) = a$ and $f(b) = b$ for two distinct points $a, b \in \mathbb{D}$, then $f(z) = z$ for all $z \in \mathbb{D}$.",
  expl=r"Conjugate by the disc automorphism $\varphi_a(z) = (z-a)/(1-\bar a z)$: $g = \varphi_a \circ f \circ \varphi_{-a}$ maps $\mathbb{D}$ to itself, $g(0) = 0$ and $g(u_0) = u_0$ for $u_0 = \varphi_a(b) \ne 0$. "
       r"The function $h(u) = g(u)/u$ (the `dslope` of $g$ at $0$) is holomorphic on $\mathbb{D}$ with $|h| \le 1$ by the Schwarz lemma, and $h(u_0) = 1$, so by the maximum modulus principle $h \equiv 1$, i.e. $g = \mathrm{id}$. "
       r"Undoing the conjugation, $f(z) = \varphi_{-a}(g(\varphi_a(z))) = z$."),
 dict(name='norm_deriv_le_two_mul_re', file='Classical.lean', title="Carathéodory's inequality |f'(0)| ≤ 2 Re f(0)",
  source='C. Carathéodory (1907); see e.g. P. Duren, Univalent Functions, §2.1',
  nl=r"Let $f$ be holomorphic on the unit disc with $\operatorname{Re} f(z) > 0$ for all $|z| < 1$. Then $|f'(0)| \le 2 \operatorname{Re} f(0)$. "
     r"(For $f(0) = 1$ this is the coefficient bound $|a_1| \le 2$ for functions of positive real part.)",
  expl=r"Let $a = f(0)$ and $g = (f - a)/(f + \bar a)$; the denominator does not vanish because $\operatorname{Re}(f + \bar a) > 0$. "
       r"From $|f + \bar a|^2 - |f - a|^2 = 4 \operatorname{Re} f \operatorname{Re} a > 0$ we get $|g| < 1$, and $g(0) = 0$. Cauchy's estimate (Mathlib's `norm_deriv_le_div_of_mapsTo_ball`) gives $|g'(0)| \le 1$, "
       r"and the quotient rule gives $g'(0) = f'(0)/(a + \bar a) = f'(0)/(2 \operatorname{Re} a)$."),
 dict(name='eqOn_of_isMinOn_norm', file='Classical.lean', title='Minimum modulus principle',
  source='Classical',
  nl=r"Let $U \subseteq \mathbb{C}$ be open and connected and $f$ holomorphic and zero-free on $U$. If $|f|$ attains its minimum over $U$ at a point $c \in U$, then $f$ is constant on $U$.",
  expl=r"$1/f$ is holomorphic on $U$ and $|1/f|$ attains its maximum at $c$, so by the maximum modulus principle (Mathlib's `Complex.eqOn_of_isPreconnected_of_isMaxOn_norm`) $1/f$ is constant on $U$, hence so is $f$."),
 dict(name='exists_mem_frontier_isMinOn_norm', file='Classical.lean', title='Minimum modulus principle (boundary form)',
  source='Classical',
  nl=r"Let $U \subseteq \mathbb{C}$ be a non-empty bounded set and let $f$ be holomorphic on $U$ and continuous on $\overline U$, with no zeros on $\overline U$. Then $|f|$ attains its minimum over $\overline U$ at a point of the boundary $\partial U$.",
  expl=r"Apply the boundary maximum principle (Mathlib's `Complex.exists_mem_frontier_isMaxOn_norm`) to $1/f$, which is holomorphic on $U$ and continuous on $\overline U$ because $f$ has no zeros there; a maximum of $|1/f|$ is a minimum of $|f|$."),
 dict(name='eq_of_re_mul_le', file='Classical.lean', title='An entire function with values in a half-plane is constant',
  source='Classical corollary of Liouville\'s theorem',
  nl=r"Let $f$ be entire and suppose there are $a \ne 0$ and $b \in \mathbb{R}$ with $\operatorname{Re}(a f(z)) \le b$ for all $z$, i.e. $f(\mathbb{C})$ lies in a closed half-plane. Then $f$ is constant.",
  expl=r"$e^{a f}$ is entire and $|e^{a f}| = e^{\operatorname{Re}(a f)} \le e^b$, so it is constant by Liouville's theorem. Differentiating, $a f'(z) e^{a f(z)} = 0$, so $f' \equiv 0$ and $f$ is constant."),
 dict(name='eq_of_re_le', file='Classical.lean', title='An entire function with real part bounded above is constant',
  source='Classical corollary of Liouville\'s theorem',
  nl=r"If $f$ is entire and $\operatorname{Re} f(z) \le b$ for all $z \in \mathbb{C}$, then $f$ is constant.",
  expl=r"The case $a = 1$ of `ComplexAnalysisExtra.eq_of_re_mul_le` (an entire function with values in a half-plane is constant)."),
 dict(name='exists_polynomial_of_meromorphicAt_inv', file='Classical.lean', title='Entire functions meromorphic at infinity are polynomials',
  source='Classical',
  nl=r"Let $f$ be entire. If $w \mapsto f(1/w)$ is meromorphic at $w = 0$ (that is, $f$ has at worst a pole at $\infty$), then $f$ is a polynomial.",
  expl=r"Meromorphy at $0$ gives $n$ with $w^n f(1/w)$ analytic, hence bounded by some $M$ on $|w| < r$. So $|f(z)| \le M |z|^n$ for $|z| > 1/r$, and $f$ is bounded on the closed disc $|z| \le 1/r$; together $|f(z)| \le C(1 + |z|)^n$ on $\mathbb{C}$. "
       r"By Liouville's theorem with polynomial growth (proved inside the solution from Cauchy's estimates and the Taylor expansion of an entire function; the same statement is on Prove2Me as `GlobalTheory.entire_exists_polynomial_of_poly_bound`), $f$ is a polynomial."),
 dict(name='meromorphicAt_of_tendsto_cobounded', file='Classical.lean', title='An isolated singularity where |f| → ∞ is a pole',
  source='Classical; see L. V. Ahlfors, Complex Analysis, Ch. 4, §3.3',
  nl=r"Let $f$ be holomorphic on a punctured neighbourhood of $c$ and suppose $|f(z)| \to \infty$ as $z \to c$. Then $f$ is meromorphic at $c$ and its order there is negative, i.e. $c$ is a pole.",
  expl=r"If $f$ were not meromorphic at $c$, then by Casorati–Weierstrass (`ComplexAnalysisExtra.casorati_weierstrass`) the image of every punctured neighbourhood would be dense. But on a punctured neighbourhood where $|f| > 1$ the image misses the unit disc. "
       r"So $f$ is meromorphic, and Mathlib's `tendsto_cobounded_iff_meromorphicOrderAt_neg` turns $|f| \to \infty$ into a negative order."),
 dict(name='exists_polynomial_of_tendsto_cobounded', file='Classical.lean', title='An entire function with |f(z)| → ∞ as |z| → ∞ is a polynomial',
  source='Classical',
  nl=r"If $f$ is entire and $|f(z)| \to \infty$ as $|z| \to \infty$ (equivalently, $f$ is a proper map $\mathbb{C} \to \mathbb{C}$), then $f$ is a polynomial.",
  expl=r"The function $w \mapsto f(1/w)$ is holomorphic on $\mathbb{C} \setminus \{0\}$ and tends to $\infty$ as $w \to 0$, so by `ComplexAnalysisExtra.meromorphicAt_of_tendsto_cobounded` it is meromorphic at $0$. "
       r"Then `ComplexAnalysisExtra.exists_polynomial_of_meromorphicAt_inv` says $f$ is a polynomial."),
 dict(name='exists_cos_sin_of_sq_add_sq', file='Classical.lean', title='Entire solutions of f² + g² = 1 are cos h, sin h',
  source='Classical exercise; see e.g. J. B. Conway, Functions of One Complex Variable I',
  nl=r"If $f$ and $g$ are entire with $f(z)^2 + g(z)^2 = 1$ for all $z$, then there is an entire $h$ with $f = \cos h$ and $g = \sin h$.",
  expl=r"$(f + ig)(f - ig) = f^2 + g^2 = 1$, so $u = f + ig$ has no zeros. A zero-free entire function has an entire logarithm (proved in the solution: take a primitive $F$ of $u'/u$, which exists because entire functions are conservative, Mathlib's `wedgeIntegral`; then $u e^{-F}$ has zero derivative; the same fact is on Prove2Me as `entire_has_entire_log_of_no_zeros`). "
       r"So $u = e^L$ and $f - ig = 1/u = e^{-L}$. With $h = -iL$: $\cos h = (e^{L} + e^{-L})/2 = f$ and $\sin h = i(e^{-L} - e^{L})/2 = g$."),
 dict(name='exists_eq_const_mul_of_norm_le', file='Classical.lean', title='|f| ≤ |g| for entire functions forces f = c g',
  source='Classical exercise',
  nl=r"If $f$ and $g$ are entire and $|f(z)| \le |g(z)|$ for all $z \in \mathbb{C}$, then $f = c\,g$ for some constant $c \in \mathbb{C}$.",
  expl=r"If $g$ vanishes on an open set, then $g \equiv 0$ by the identity theorem, so $f \equiv 0$. Otherwise the zeros of $g$ are isolated. The quotient $f/g$ is holomorphic off the zeros of $g$ and bounded by $1$, so each zero is a removable singularity "
       r"(Mathlib's `differentiableOn_update_limUnder_of_bddAbove`). The extension $H$ is entire with $|H| \le 1$ (also at the zeros, by continuity), so it is a constant $c$ by Liouville. Then $f = c g$ off the zeros of $g$, and at a zero $|f| \le |g| = 0$."),
 dict(name='eq_of_tendsto_div', file='Further.lean', title='An entire function with f(z)/z → 0 is constant',
  source='Classical refinement of Liouville\'s theorem; see e.g. J. B. Conway, Functions of One Complex Variable I, Ch. IV',
  nl=r"If $f : \mathbb{C} \to \mathbb{C}$ is entire and $f(z)/z \to 0$ as $|z| \to \infty$ (sublinear growth), then $f$ is constant: $f(z) = f(w)$ for all $z, w$.",
  expl=r"Let $g = $ `dslope f 0`, i.e. $g(z) = (f(z) - f(0))/z$ for $z \ne 0$ and $g(0) = f'(0)$; it is entire (Mathlib's `differentiableOn_dslope`). "
       r"For $z \ne 0$, $g(z) = f(z)/z - f(0)/z \to 0$ as $|z| \to \infty$. An entire function with a limit at infinity is constant equal to that limit "
       r"(Mathlib's `Differentiable.apply_eq_of_tendsto_cocompact`), so $g \equiv 0$ and $f(z) = f(0)$ for every $z \ne 0$, hence for all $z$."),
 dict(name='eq_of_forall_ne_add_mul', file='Further.lean', title='An entire function omitting a ray is constant',
  source='Classical exercise; a special case of the little Picard theorem',
  nl=r"Let $a, b \in \mathbb{C}$ with $b \ne 0$. If $f$ is entire and never takes a value on the closed ray $\{a + tb : t \ge 0\}$, then $f$ is constant.",
  expl=r"Put $u = -(f - a)/b$. Since $f$ omits the ray, $u$ omits $(-\infty, 0]$, so $u$ takes values in the slit plane, where the principal square root $\sqrt{\cdot} = (\cdot)^{1/2}$ is holomorphic. "
       r"Then $g = u^{1/2}$ is entire with $\operatorname{Re} g \ge 0$, i.e. $\operatorname{Re}(-g) \le 0$, so $g$ is constant by `ComplexAnalysisExtra.eq_of_re_mul_le` (an entire function whose real part, after a rotation, is bounded above is constant). "
       r"Hence $u = g^2$ is constant and so is $f = a - bu$."),
 dict(name='const_or_id_of_comp_self', file='Further.lean', title='Holomorphic idempotents f ∘ f = f are constant or the identity',
  source='Classical exercise',
  nl=r"Let $U \subseteq \mathbb{C}$ be open and connected, and let $f$ be holomorphic on $U$ with $f(U) \subseteq U$ and $f(f(z)) = f(z)$ for all $z \in U$. Then $f$ is constant on $U$ or $f(z) = z$ for all $z \in U$.",
  expl=r"By the open mapping theorem (Mathlib's `AnalyticOnNhd.is_constant_or_isOpen`), either $f$ is constant on $U$ or $f(U)$ is open. In the second case $f$ equals the identity on the non-empty open set $f(U) \subseteq U$, because $f(f(x)) = f(x)$. "
       r"By the identity theorem (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`) $f$ is the identity on all of $U$."),
 dict(name='entire_involutive', file='Further.lean', title='Entire involutions are z ↦ z and z ↦ b − z',
  source='Classical exercise',
  nl=r"If $f$ is entire and $f(f(z)) = z$ for all $z \in \mathbb{C}$, then either $f(z) = z$ for all $z$, or there is $b \in \mathbb{C}$ with $f(z) = b - z$ for all $z$.",
  expl=r"An involution is injective, so by `ComplexAnalysisExtra.injective_entire_iff_affine` $f(z) = az + b$ with $a \ne 0$. Then $f(f(z)) = a^2 z + ab + b = z$; at $z = 0$ and $z = 1$ this gives $a^2 = 1$ and $(a+1)b = 0$. "
       r"If $a = 1$ then $b = 0$ and $f$ is the identity; if $a = -1$ then $f(z) = b - z$."),
 dict(name='exists_norm_eq_one_leadingCoeff_le', file='Further.lean', title='A polynomial is at least its leading coefficient somewhere on the unit circle',
  source='Classical; a consequence of the maximum modulus principle',
  nl=r"For every complex polynomial $p$ there is $z$ with $|z| = 1$ and $|p(z)| \ge |a_n|$, where $a_n$ is the leading coefficient of $p$. In particular a monic polynomial has $\max_{|z|=1} |p(z)| \ge 1$.",
  expl=r"Let $q$ be the reversed polynomial (`Polynomial.reverse`), so $q(0) = a_n$ (`Polynomial.coeff_zero_reverse`) and $q(w)\,w^{n} = p(1/w)$ for $w \ne 0$ (`Polynomial.eval₂_reverse_mul_pow`). "
       r"By the maximum modulus principle (Mathlib's `Complex.exists_mem_frontier_isMaxOn_norm` on the unit disc) there is $w$ with $|w| = 1$ and $|q(w)| \ge |q(0)| = |a_n|$. Then $z = 1/w$ has $|z| = 1$ and $|p(z)| = |q(w)|\,|w|^n = |q(w)| \ge |a_n|$."),
 dict(name='norm_deriv_mul_le', file='Further.lean', title='Schwarz–Pick lemma, derivative form',
  source='G. Pick (1915); see L. V. Ahlfors, Conformal Invariants, Ch. 1',
  nl=r"If $f$ is holomorphic on the unit disc $\mathbb{D}$ with $f(\mathbb{D}) \subseteq \mathbb{D}$, then for every $z \in \mathbb{D}$: $|f'(z)|\,(1 - |z|^2) \le 1 - |f(z)|^2$.",
  expl=r"Let $\varphi_a(z) = (z - a)/(1 - \bar a z)$, a holomorphic self-map of $\mathbb{D}$ with $\varphi_a'(x) = (1 - |a|^2)/(1 - \bar a x)^2$ (helpers copied into the solution). Fix $z$, put $w = f(z)$ and $g = \varphi_w \circ f \circ \varphi_{-z}$. "
       r"Then $g$ maps $\mathbb{D}$ into $\mathbb{D}$ and $g(0) = 0$, so $|g'(0)| \le 1$ by the Schwarz lemma (Mathlib's `norm_deriv_le_div_of_mapsTo_ball`). By the chain rule "
       r"$g'(0) = \varphi_w'(w)\,f'(z)\,\varphi_{-z}'(0) = f'(z)(1 - |z|^2)/(1 - |w|^2)$, which gives the inequality."),
 dict(name='little_picard', file='Picard.lean', title='Little Picard theorem',
  source='É. Picard (1879); proof via Schottky\'s theorem, see L. V. Ahlfors, Complex Analysis, 3rd ed., Ch. 8, §3, or J. B. Conway, Functions of One Complex Variable I, Ch. XII',
  nl=r"If $f : \mathbb{C} \to \mathbb{C}$ is entire and omits two distinct values $a \neq b$ (i.e. $f(z) \ne a$ and $f(z) \ne b$ for all $z$), then $f$ is constant: $f(z) = f(w)$ for all $z, w$.",
  expl=r"Put $g = (f - a)/(b - a)$, an entire function omitting $0$ and $1$. Schottky's theorem (the Prove2Me theorem `MilnorDynamics.schottky_bound`, imported, with $r = 1/2$ and $M = |g(0)|$) gives $C$ such that every $h$ holomorphic on the unit disc, omitting $0$ and $1$, with $|h(0)| \le |g(0)|$, satisfies $|h| \le C$ on $|z| \le 1/2$. "
       r"For any $w$ apply it to $h(u) = g(Ru)$ with $R = 2|w| + 1$ at $u = w/R$: $|g(w)| \le C$. So $g$ is bounded, hence constant by Liouville's theorem, and so is $f = a + (b-a)g$."),
 dict(name='exp_add_exp_eq_one', file='Picard.lean', title='Entire solutions of e^f + e^g = 1 are constant',
  source='Classical application of the little Picard theorem',
  nl=r"If $f$ and $g$ are entire and $e^{f(z)} + e^{g(z)} = 1$ for all $z$, then $f$ and $g$ are constant.",
  expl=r"$e^f$ never vanishes, and $e^f = 1 - e^g \ne 1$. So $e^f$ is an entire function omitting $0$ and $1$, and it is constant by the little Picard theorem (`ComplexAnalysisExtra.little_picard`, imported). Then $0 = (e^f)' = e^f f'$ gives $f' = 0$, so $f$ is constant (`is_const_of_deriv_eq_zero`). The same argument applies to $g$."),
 dict(name='great_picard', file='Picard.lean', title='Great Picard theorem',
  source='É. Picard (1880); proof via Schottky\'s theorem, see J. B. Conway, Functions of One Complex Variable I, Ch. XII, §4',
  nl=r"Let $f$ be holomorphic on a punctured neighbourhood of $c \in \mathbb{C}$ and suppose that, on some punctured neighbourhood of $c$, $f$ omits two distinct values $a \neq b$. Then $f$ is meromorphic at $c$; that is, $c$ is a removable singularity or a pole, not an essential singularity.",
  expl=r"Normalise to $g = (f-a)/(b-a)$, holomorphic on $0 < |z - c| < \rho$ and omitting $0, 1$. Let $C$ be the constant of Schottky's theorem (the Prove2Me theorem `MilnorDynamics.schottky_bound`, imported) for $r = 1/2$, $M = 1$. "
       r"Circle step: if $t + 2\pi \le \log\rho$ and $|g(c + e^t)| \le 1$, apply Schottky to $u \mapsto g(c + \exp(t + Ru))$ with $R = \log\rho - t \ge 2\pi$ (holomorphic on the unit disc, omitting $0, 1$); a point $z$ with $|z - c| = e^t$ is $c + \exp(t + Ru)$ for $u = i\arg(z-c)/R$, $|u| \le \pi/R \le 1/2$, so $|g| \le C$ on the whole circle $|z - c| = e^t$. "
       r"With $T = \log\rho - 2\pi$ and $t_n = T - n$: for each $n$, $|g(c + e^{t_n})| \le 1$ or $|1/g(c + e^{t_n})| < 1$, and $1/g$ also omits $0$ and $1$. So $h = g$ or $h = 1/g$ has $|h(c + e^{t_n})| \le 1$ for arbitrarily large $n$. Then $|h| \le C$ on circles of radius $e^{t_n} \to 0$, by the maximum modulus principle on the annuli between them $|h| \le C$ on a punctured disc, and Riemann's removable singularity theorem makes $h$ analytic at $c$ after redefinition at $c$. Hence $g$, and $f = a + (b-a)g$, are meromorphic at $c$."),
 dict(name='great_picard_frequently', file='Picard.lean', title='Great Picard theorem: every value but one is taken infinitely often near an essential singularity',
  source='É. Picard (1880)',
  nl=r"Let $f$ be holomorphic on a punctured neighbourhood of $c$, and suppose $c$ is an essential singularity (i.e. $f$ is not meromorphic at $c$). Then for any two distinct values $a \ne b$, at least one of them is taken by $f$ at points accumulating at $c$ (in every punctured neighbourhood of $c$). Hence $f$ takes every complex value, with at most one exception, infinitely often near $c$.",
  expl=r"If neither $a$ nor $b$ were taken frequently near $c$, then $f \ne a$ and $f \ne b$ on some punctured neighbourhood of $c$, and the great Picard theorem (`ComplexAnalysisExtra.great_picard`, imported) would make $f$ meromorphic at $c$."),
 dict(name='schwarz_reflection', file='Reflection.lean', title='Schwarz reflection principle',
  source='H. A. Schwarz (1870); see L. V. Ahlfors, Complex Analysis, 3rd ed., Ch. 4, §6.5',
  nl=r"Let $U \subseteq \mathbb{C}$ be open and symmetric under complex conjugation. Let $f$ be continuous on $U \cap \{\operatorname{Im} z \ge 0\}$, holomorphic on $U \cap \{\operatorname{Im} z > 0\}$, and real-valued on $U \cap \mathbb{R}$. Then there is a function $F$, holomorphic on $U$, which agrees with $f$ on $U \cap \{\operatorname{Im} z \ge 0\}$ and satisfies $F(\bar z) = \overline{F(z)}$ for $z \in U$.",
  expl=r"Define $F = f$ on $\operatorname{Im} z \ge 0$ and $F(z) = \overline{f(\bar z)}$ on $\operatorname{Im} z < 0$. Because $f$ is real on the axis the two formulas agree there, so $F$ is continuous on $U$ (gluing along the closed half-planes); it is holomorphic off the axis (below the axis by `DifferentiableAt.conj_conj`). "
       r"By Morera's theorem in Mathlib's form `isConservativeOn_and_continuousOn_iff_isDifferentiableOn` it suffices that the integral of $F$ around every rectangle in $U$ vanishes. A rectangle not crossing the axis has $F$ continuous on it and holomorphic inside, so its integral is $0$ (`integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`). A rectangle crossing the axis is cut along the axis into two such rectangles; the two integrals along the common edge cancel and the vertical integrals add up (`intervalIntegral.integral_add_adjacent_intervals`)."),
]
man = {'tag': TAGS[0], 'environment': {'lean': 'leanprover/lean4:v4.33.1', 'mathlib_rev': ENV},
       'definitions': [], 'theorems': [], 'solutions': []}
IMPORTS = {'injective_entire_iff_affine': ['casorati_weierstrass', 'polynomial_eval_injective'],
           'eq_of_re_le': ['eq_of_re_mul_le'],
           'meromorphicAt_of_tendsto_cobounded': ['casorati_weierstrass'],
           'exists_polynomial_of_tendsto_cobounded': ['meromorphicAt_of_tendsto_cobounded', 'exists_polynomial_of_meromorphicAt_inv'],
           'eq_of_forall_ne_add_mul': ['eq_of_re_mul_le'],
           'entire_involutive': ['injective_entire_iff_affine'],
           'exp_add_exp_eq_one': ['little_picard'],
           'great_picard_frequently': ['great_picard']}
# imports of Prove2Me theorems by other authors (full names; recorded in the manifest only)
EXTERNAL = {'little_picard': ['MilnorDynamics.schottky_bound'], 'great_picard': ['MilnorDynamics.schottky_bound']}
for it in ITEMS:
    full = f'{NS}.{it["name"]}'; slug = full.replace('.', '_')
    txt = read(f'Theorems/Thm_{slug}.lean')
    pre = txt.split(f'theorem {full}')[0]; stmt = txt[len(pre):].rstrip('\n')
    assert stmt.endswith(':= by sorry')
    man['theorems'].append({'theorem_name': full, 'theorem_title': it['title'], 'preamble': pre, 'formal_statement': stmt,
        'natural_language_statement': it['nl'] + '\n\n' + repo(it.get('file', 'Holomorphic.lean')), 'source': it['source'], 'tags': TAGS, 'env': ENV,
        'private': False, 'statement_draft': False, 'is_target': True})
    man['solutions'].append({'theorem_name': full, 'file': f'Solutions/Sol_{slug}.lean', 'proof_type': 'prove',
        'explanation': it['expl'], 'imports_theorems': [f'{NS}.{i}' for i in IMPORTS.get(it['name'], [])] + EXTERNAL.get(it['name'], [])})
# Solutions of open Prove2Me theorems by other authors.
# QubitFreqSensing.theorem_5_4 is Rouché's theorem on the disc |z| < r; its solution carries Rouché for any centre
# (`ComplexAnalysisExtra.rouche` in Rouche.lean) as a helper and imports the argument principle.
OPEN = [dict(theorem='QubitFreqSensing.theorem_5_4', theorem_id='6223994b-250e-4273-a23f-d13a44f2e0b6',
  imports=['Complex.circleIntegral_mul_deriv_div_sub_eq_sum_analyticOrderNatAt'],
  expl=r"Put $h_s = f + s g$ for $s \in [0,1]$. On the circle $|h_s| \ge |f| - s|g| > 0$. By the argument principle on a disc (the Prove2Me theorem `Complex.circleIntegral_mul_deriv_div_sub_eq_sum_analyticOrderNatAt`, imported, with weight $G = 1$ and value $t = 0$) "
       r"$\oint h_s'/h_s = 2\pi i\,N(s)$, where $N(s) = \sum_{|z - z_0|<r} \operatorname{ord}_z h_s \in \mathbb{N}$. "
       r"Writing the circle integral as $\int_0^{2\pi}$ and using $h_s' = f' + s g'$ on the circle, the integrand is jointly continuous in $(s, \theta)$ (the parameter is clamped to $[0,1]$ with `projIcc`), so $s \mapsto \oint h_s'/h_s$ is continuous "
       r"(`intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`). Hence $N$ is a continuous $\mathbb{N}$-valued function on the connected set $[0,1]$, so it is constant (`IsPreconnected.constant`), and $N(0) = N(1)$ is the claim.")]
for o in OPEN:
    man['solutions'].append({'theorem_name': o['theorem'], 'file': f"Solutions/Sol_{o['theorem'].replace('.', '_')}.lean",
        'theorem_id': o['theorem_id'], 'proof_type': 'prove', 'explanation': o['expl'], 'imports_theorems': o['imports']})
json.dump(man, open(os.path.join(here, 'upload_manifest.json'), 'w'), indent=1, ensure_ascii=False)
print('ok', len(man['theorems']))
