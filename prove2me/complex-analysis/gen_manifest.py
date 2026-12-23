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
]
man = {'tag': TAGS[0], 'environment': {'lean': 'leanprover/lean4:v4.33.1', 'mathlib_rev': ENV},
       'definitions': [], 'theorems': [], 'solutions': []}
IMPORTS = {'injective_entire_iff_affine': ['casorati_weierstrass', 'polynomial_eval_injective'],
           'eq_of_re_le': ['eq_of_re_mul_le'],
           'meromorphicAt_of_tendsto_cobounded': ['casorati_weierstrass'],
           'exists_polynomial_of_tendsto_cobounded': ['meromorphicAt_of_tendsto_cobounded', 'exists_polynomial_of_meromorphicAt_inv']}
for it in ITEMS:
    full = f'{NS}.{it["name"]}'; slug = full.replace('.', '_')
    txt = read(f'Theorems/Thm_{slug}.lean')
    pre = txt.split(f'theorem {full}')[0]; stmt = txt[len(pre):].rstrip('\n')
    assert stmt.endswith(':= by sorry')
    man['theorems'].append({'theorem_name': full, 'theorem_title': it['title'], 'preamble': pre, 'formal_statement': stmt,
        'natural_language_statement': it['nl'] + '\n\n' + repo(it.get('file', 'Holomorphic.lean')), 'source': it['source'], 'tags': TAGS, 'env': ENV,
        'private': False, 'statement_draft': False, 'is_target': True})
    man['solutions'].append({'theorem_name': full, 'file': f'Solutions/Sol_{slug}.lean', 'proof_type': 'prove',
        'explanation': it['expl'], 'imports_theorems': [f'{NS}.{i}' for i in IMPORTS.get(it['name'], [])]})
json.dump(man, open(os.path.join(here, 'upload_manifest.json'), 'w'), indent=1, ensure_ascii=False)
print('ok', len(man['theorems']))
