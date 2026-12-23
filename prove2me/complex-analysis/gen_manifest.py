#!/usr/bin/env python3
"""Write upload_manifest.json for the complex-analysis package (run cut.py first)."""
import json, os
here = os.path.dirname(os.path.abspath(__file__)); S = os.path.join(here, 'staged')
ENV = '0df444a360eaa60ab8c11dca51a86af692955474'
NS = 'ComplexAnalysisExtra'
TAGS = ['complex-analysis']
REPO = ('Lean source: `ComplexAnalysis/ComplexAnalysis/Holomorphic.lean` in the ErdosMath repository '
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
]
man = {'tag': TAGS[0], 'environment': {'lean': 'leanprover/lean4:v4.33.1', 'mathlib_rev': ENV},
       'definitions': [], 'theorems': [], 'solutions': []}
IMPORTS = {'injective_entire_iff_affine': ['casorati_weierstrass', 'polynomial_eval_injective']}
for it in ITEMS:
    full = f'{NS}.{it["name"]}'; slug = full.replace('.', '_')
    txt = read(f'Theorems/Thm_{slug}.lean')
    pre = txt.split(f'theorem {full}')[0]; stmt = txt[len(pre):].rstrip('\n')
    assert stmt.endswith(':= by sorry')
    man['theorems'].append({'theorem_name': full, 'theorem_title': it['title'], 'preamble': pre, 'formal_statement': stmt,
        'natural_language_statement': it['nl'] + '\n\n' + REPO, 'source': it['source'], 'tags': TAGS, 'env': ENV,
        'private': False, 'statement_draft': False, 'is_target': True})
    man['solutions'].append({'theorem_name': full, 'file': f'Solutions/Sol_{slug}.lean', 'proof_type': 'prove',
        'explanation': it['expl'], 'imports_theorems': [f'{NS}.{i}' for i in IMPORTS.get(it['name'], [])]})
json.dump(man, open(os.path.join(here, 'upload_manifest.json'), 'w'), indent=1, ensure_ascii=False)
print('ok', len(man['theorems']))
