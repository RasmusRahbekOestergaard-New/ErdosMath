#!/usr/bin/env python3
"""Cut KTheory/KTheory/{K1Field,Steinberg,MilnorK}.lean into Prove2Me items and write upload_manifest.json.

No new definitions: the Milnor K-theory items are stated on the Prove2Me definition
Def_MilnorConjecture_MilnorK (faef929e-4040-4628-9b4b-6ce3287ccbfd), a verbatim copy of which is in
KTheory/Definitions/ for local builds. Each solution is its source file(s) with every theorem made
private, followed by `theorem solution` with the exact statement type."""
import json, os, re, shutil
here = os.path.dirname(os.path.abspath(__file__)); S = os.path.join(here, 'staged')
ROOT = os.path.join(here, '..', '..', 'KTheory')
SRC_DIR = os.path.join(ROOT, 'KTheory')
ENV = '0df444a360eaa60ab8c11dca51a86af692955474'
SRC = "Rasmus Østergaard and contributors, erdosmath repository (KTheory folder), 2026"
TAGS = ['k-theory']
DEF = 'Def_MilnorConjecture_MilnorK'
PRE_K1 = 'import Mathlib\n\nopen Matrix\n\n'
PRE_ST = 'import Mathlib\n\n'
PRE_MK = f'import Mathlib\nimport Definitions.{DEF}\n\nopen MilnorConjecture\n\n'

def body_of(fname):
    src = open(os.path.join(SRC_DIR, fname), encoding='utf-8').read()
    assert 'sorry' not in src and 'native_decide' not in src
    src = re.sub(r'^import .*\n', '', src, flags=re.M)
    src = re.sub(r'^theorem ', 'private theorem ', src, flags=re.M)
    src = re.sub(r'^(noncomputable )?def ', lambda m: 'private ' + (m.group(1) or '') + 'def ', src, flags=re.M)
    return src.strip() + '\n'

FILES = {'K1': (PRE_K1, ['K1Field.lean'], 'Matrix'), 'ST': (PRE_ST, ['Steinberg.lean'], None),
         'MK': (PRE_MK, ['Steinberg.lean', 'MilnorK.lean'], 'MilnorConjecture')}
GL = "{ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]"
HYP = "(H : Fintype.card ι ≠ 2 ∨ ∃ u : F, u ≠ 0 ∧ u ≠ 1)"
T = {}  # short -> (group, title, signature, args, nl, explanation, target)
T['commutator_eq_ker_det'] = ('K1', 'The commutator subgroup of GLₙ(F) is SLₙ(F)',
  f"{GL}\n    {HYP} :\n    commutator (GL ι F) = (GeneralLinearGroup.det : GL ι F →* Fˣ).ker", ' H',
  r"Let $F$ be a field and $\iota$ a finite index set. Unless $|\iota| = 2$ and $F = \mathbb{F}_2$, the commutator subgroup of $\mathrm{GL}_\iota(F)$ equals the kernel of the determinant, $\mathrm{SL}_\iota(F)$. Equivalently $SK_1$ vanishes at every finite level: every matrix of determinant $1$ is a product of commutators.",
  r"$[\mathrm{GL}, \mathrm{GL}] \subseteq \ker \det$ because $F^\times$ is abelian. Conversely, by Mathlib's row reduction every $M \in \mathrm{SL}_\iota(F)$ is a product of transvections $t_{ij}(a) = 1 + aE_{ij}$ and matrices $\mathrm{diag}(c \text{ at } i,\ c^{-1} \text{ at } j)$, so it suffices that these are commutators in $\mathrm{GL}_\iota(F)$. If some $k \ne i, j$ exists, $t_{ij}(a) = [t_{ik}(a), t_{kj}(1)]$. Otherwise $|\iota| = 2$ and by hypothesis there is $u \ne 0, 1$ in $F$; with $D = \mathrm{diag}(u \text{ at } i)$, $D\,t_{ij}(b)\,D^{-1} = t_{ij}(ub)$, so $[D, t_{ij}(b)] = t_{ij}((u-1)b)$, and $b = a/(u-1)$ gives $t_{ij}(a)$. Finally, with $P$ the permutation matrix of the transposition $(i\,j)$ and $D' = \mathrm{diag}(c^{-1} \text{ at } i)$, $P D' P^{-1} = \mathrm{diag}(c^{-1} \text{ at } j)$, so $[P, D'] = \mathrm{diag}(c \text{ at } i,\ c^{-1} \text{ at } j)$. If $|\iota| \le 1$, a determinant-one matrix is the identity.", True)
T['exists_abelianization_mulEquiv_units'] = ('K1', 'K₁ of a field: GLₙ(F)ᵃᵇ ≅ Fˣ via the determinant',
  "{ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {F : Type*} [Field F]\n    " + HYP + " :\n    ∃ e : Abelianization (GL ι F) ≃* Fˣ,\n      ∀ g : GL ι F, e (Abelianization.of g) = GeneralLinearGroup.det g", ' H',
  r"For a field $F$ and a nonempty finite index set $\iota$, except for $|\iota| = 2$, $F = \mathbb{F}_2$, the determinant induces an isomorphism $\mathrm{GL}_\iota(F)^{\mathrm{ab}} \cong F^\times$. This is the finite-level form of $K_1(F) \cong F^\times$.",
  r"The determinant $\mathrm{GL}_\iota(F) \to F^\times$ is surjective ($\mathrm{diag}(u \text{ at } i_0)$ has determinant $u$), and its kernel is the commutator subgroup by the theorem that $[\mathrm{GL}_\iota(F), \mathrm{GL}_\iota(F)] = \mathrm{SL}_\iota(F)$ (proved in the same file: transvections and two-entry diagonal matrices of determinant $1$ are commutators). The first isomorphism theorem gives $\mathrm{GL}_\iota(F)/[\mathrm{GL},\mathrm{GL}] \cong F^\times$, and the isomorphism sends the class of $g$ to $\det g$.", True)
T['commutator_GL_two_zmod_two_ne_ker_det'] = ('K1', 'The exception: in GL₂(𝔽₂) the commutator subgroup is not SL₂',
  ":\n    commutator (GL (Fin 2) (ZMod 2)) ≠ (GeneralLinearGroup.det : GL (Fin 2) (ZMod 2) →* _).ker", '',
  r"The exception in $[\mathrm{GL}_n(F), \mathrm{GL}_n(F)] = \mathrm{SL}_n(F)$ is genuine: for $\mathrm{GL}_2(\mathbb{F}_2) \cong S_3$ the commutator subgroup is not the kernel of the determinant (which is the whole group).",
  r"Every element of $\mathbb{F}_2^\times$ is $1$, so the kernel of the determinant is everything. $\mathrm{GL}_2(\mathbb{F}_2)$ permutes the four vectors of $\mathbb{F}_2^2$; composing with the sign of a permutation gives a homomorphism to the abelian group $\{\pm 1\}$, which kills all commutators. The matrix swapping the two coordinates fixes $(0,0)$ and $(1,1)$ and swaps $(1,0)$ and $(0,1)$, so its sign is $-1$ (checked by `decide`), and it is not in the commutator subgroup.", False)
T['exists_not_isSquare_and_not_isSquare_one_sub'] = ('ST', 'In a finite field of odd characteristic, u and 1 − u can both be non-squares',
  "{F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :\n    ∃ u : F, ¬IsSquare u ∧ ¬IsSquare (1 - u)", ' hF',
  r"In a finite field $F$ of odd characteristic there is an element $u$ such that neither $u$ nor $1 - u$ is a square.",
  r"Suppose not: $1 - u$ is a square whenever $u$ is a non-square. Fix a non-square $\nu$ (it exists in odd characteristic). Let $S$ be the set of nonzero squares. For $s \in S$, $\nu s$ is a non-square, so $1 - \nu s$ is a square; it is nonzero (else $\nu s = 1$ would be a square) and different from $1$ (as $\nu s \ne 0$). So $s \mapsto 1 - \nu s$ maps $S$ injectively into $S \setminus \{1\}$, which is impossible since $1 \in S$ and $S$ is finite.", False)
T['steinberg_symbol_eq_zero_of_finite'] = ('ST', 'Steinberg symbols on a finite field are trivial',
  "{F : Type*} [Field F] [Finite F] {A : Type*} [AddCommGroup A] (B : Fˣ → Fˣ → A)\n    (hl : ∀ x y z, B (x * y) z = B x z + B y z) (hr : ∀ x y z, B x (y * z) = B x y + B x z)\n    (hs : ∀ x y : Fˣ, (x : F) + y = 1 → B x y = 0) (x y : Fˣ) : B x y = 0", ' B hl hr hs x y',
  r"**Steinberg.** Let $F$ be a finite field and $A$ an abelian group. Every Steinberg symbol $B : F^\times \times F^\times \to A$ (multiplicative in each variable, with $B(x, y) = 0$ whenever $x + y = 1$) is identically zero. In particular $K_2(\mathbb{F}_q) = 0$.",
  r"From the axioms: $B(1, y) = B(x, 1) = 0$, $B(x^{-1}, y) = -B(x, y)$, and $B(x, -x) = 0$ (for $x \ne 1$ write $-x = (1 - x)(1 - x^{-1})^{-1}$ and use $B(x, 1 - x) = 0 = B(x^{-1}, 1 - x^{-1})$). Hence $B(x, x) = B(x, -1)$, and $2B(x, -1) = B(x, 1) = 0$. $F^\times$ is cyclic, say generated by $g$, so $B(g^a, g^b) = ab\,B(g, g)$ and it suffices that $B(g, g) = 0$. In characteristic $2$, $-1 = 1$ and $B(g, g) = B(g, 1) = 0$. In odd characteristic choose $u$ with $u$ and $1 - u$ non-squares; then $u = g^m$, $1 - u = g^k$ with $m, k$ odd, and $0 = B(u, 1 - u) = mk\,B(g, g) = B(g, g)$ because $2B(g, g) = 0$.", True)
MK = "{F : Type} [Field F]"
T['symbol_update_mul'] = ('MK', 'Milnor symbols are multiplicative in each slot',
  f"{MK} {{n : ℕ}} (a : Fin n → Fˣ) (i : Fin n) (x y : Fˣ) :\n    symbol (Function.update a i (x * y)) =\n      symbol (Function.update a i x) + symbol (Function.update a i y)", ' a i x y',
  r"In the Milnor K-group $K^M_n(F)$, symbols are multiplicative in each slot: $\{a_1, \dots, xy, \dots, a_n\} = \{a_1, \dots, x, \dots, a_n\} + \{a_1, \dots, y, \dots, a_n\}$.",
  r"In $F^\times$ written additively, $xy$ becomes $[x] + [y]$; the pure tensor is additive in each slot (multilinearity of `PiTensorProduct.tprod`), and the quotient map is additive.", False)
T['symbol_eq_zero'] = ('MK', 'The Steinberg relation for Milnor symbols',
  f"{MK} {{n : ℕ}} (a : Fin n → Fˣ) (i j : Fin n) (hij : (i : ℕ) + 1 = j)\n    (h : (a i : F) + (a j : F) = 1) : symbol a = 0", ' a i j hij h',
  r"A Milnor symbol $\{a_1, \dots, a_n\}$ vanishes when two adjacent entries satisfy $a_i + a_{i+1} = 1$.",
  r"The pure tensor $[a_1] \otimes \cdots \otimes [a_n]$ is one of the generators of the subgroup of Steinberg relations, so its class in the quotient is zero.", False)
T['symbol_neg_right'] = ('MK', '{x, −x} = 0 in Milnor K₂',
  f"{MK} (x : Fˣ) : (symbol ![x, -x] : MilnorK F 2) = 0", ' x',
  r"For every unit $x$ of a field $F$, $\{x, -x\} = 0$ in $K^M_2(F)$.",
  r"The symbol $(x, y) \mapsto \{x, y\}$ is bimultiplicative (slot-wise multiplicativity) and satisfies the Steinberg relation. If $x = 1$, $\{1, -1\} = 0$ by multiplicativity. Otherwise $-x = (1 - x)(1 - x^{-1})^{-1}$, so $\{x, -x\} = \{x, 1 - x\} - \{x, 1 - x^{-1}\} = 0 + \{x^{-1}, 1 - x^{-1}\} = 0$.", True)
T['symbol_antisymm'] = ('MK', 'Milnor K₂ symbols are antisymmetric',
  f"{MK} (x y : Fˣ) : (symbol ![x, y] : MilnorK F 2) = -symbol ![y, x]", ' x y',
  r"For units $x, y$ of a field $F$, $\{x, y\} = -\{y, x\}$ in $K^M_2(F)$.",
  r"Expand $0 = \{xy, -xy\}$ by bimultiplicativity, writing $-xy = (-x)y$ in the first part and $x(-y)$ in the second: $0 = \{x, -x\} + \{x, y\} + \{y, x\} + \{y, -y\} = \{x, y\} + \{y, x\}$, using $\{z, -z\} = 0$.", True)
T['symbol_self'] = ('MK', '{x, x} = {x, −1} in Milnor K₂',
  f"{MK} (x : Fˣ) : (symbol ![x, x] : MilnorK F 2) = symbol ![x, -1]", ' x',
  r"For every unit $x$ of a field $F$, $\{x, x\} = \{x, -1\}$ in $K^M_2(F)$.",
  r"$0 = \{x, -x\} = \{x, -1\} + \{x, x\}$, so $\{x, x\} = -\{x, -1\} = \{x, (-1)^{-1}\} = \{x, -1\}$.", False)
T['two_nsmul_symbol_self'] = ('MK', '{x, x} is 2-torsion in Milnor K₂',
  f"{MK} (x : Fˣ) : 2 • (symbol ![x, x] : MilnorK F 2) = 0", ' x',
  r"For every unit $x$ of a field $F$, $2\{x, x\} = 0$ in $K^M_2(F)$.",
  r"$\{x, x\} = \{x, -1\}$ and $2\{x, -1\} = \{x, (-1)^2\} = \{x, 1\} = 0$.", False)
T['closure_range_symbol'] = ('MK', 'Symbols generate the Milnor K-groups',
  f"{MK} (n : ℕ) :\n    AddSubgroup.closure (Set.range (symbol : (Fin n → Fˣ) → MilnorK F n)) = ⊤", ' n',
  r"For every field $F$ and $n \ge 0$, the symbols $\{a_1, \dots, a_n\}$ generate $K^M_n(F)$ as an abelian group.",
  r"Every element of $K^M_n(F)$ is the image of an element of the tensor power, which is a sum of integer multiples of pure tensors $[a_1] \otimes \cdots \otimes [a_n]$ (induction on `PiTensorProduct`); their images are symbols.", False)
T['milnorK_eq_zero_of_finite'] = ('MK', 'Milnor K-theory of a finite field vanishes in degrees ≥ 2',
  f"{MK} [Finite F] {{n : ℕ}} (hn : 2 ≤ n) (z : MilnorK F n) : z = 0", ' hn z',
  r"**Steinberg, Milnor.** For a finite field $F$ and $n \ge 2$, $K^M_n(F) = 0$.",
  r"$K^M_n(F)$ is generated by symbols. For fixed $a$, the map $(x, y) \mapsto \{x, y, a_3, \dots, a_n\}$ (the first two slots) is a Steinberg symbol: bimultiplicative by slot-wise multiplicativity and zero when $x + y = 1$ by the Steinberg relation in slots $1, 2$. Steinberg symbols on finite fields vanish (proved in the same file: they reduce to $B(g,g)$ for a generator $g$ of the cyclic group $F^\times$, which is $2$-torsion and, in odd characteristic, equals $B(u, 1 - u) = 0$ for $u$ and $1 - u$ non-squares), so every symbol is $0$.", True)
T['exists_milnorK_zero_equiv'] = ('MK', 'K₀ᴹ(F) ≅ ℤ',
  f"{MK} :\n    ∃ e : MilnorK F 0 ≃+ ℤ, e (symbol ![]) = 1", '',
  r"For every field $F$, $K^M_0(F) \cong \mathbb{Z}$, with the empty symbol corresponding to $1$.",
  r"In degree $0$ there are no adjacent pairs, so the Steinberg subgroup is $0$ and $K^M_0(F)$ is the empty tensor power, which is $\mathbb{Z}$ (`PiTensorProduct.isEmptyEquiv`), sending the empty pure tensor to $1$.", False)
T['exists_milnorK_one_equiv'] = ('MK', 'K₁ᴹ(F) ≅ Fˣ',
  f"{MK} :\n    ∃ e : MilnorK F 1 ≃+ Additive Fˣ, ∀ x : Fˣ, e (symbol ![x]) = Additive.ofMul x", '',
  r"For every field $F$, $K^M_1(F) \cong F^\times$ (written additively), with $\{x\}$ corresponding to $x$.",
  r"In degree $1$ there are no adjacent pairs, so the Steinberg subgroup is $0$ and $K^M_1(F)$ is the one-fold tensor power of $F^\times$, which is $F^\times$ itself (`PiTensorProduct.subsingletonEquiv`), sending $[x]$ to $x$.", False)

for d in ('Theorems', 'Solutions', 'Definitions'): os.makedirs(os.path.join(S, d), exist_ok=True)
shutil.copy(os.path.join(ROOT, 'Definitions', DEF + '.lean'), os.path.join(S, 'Definitions', DEF + '.lean'))
man = {'tag': 'k-theory', 'environment': {'lean': 'leanprover/lean4:v4.33.1', 'mathlib_rev': ENV},
       'definitions': [], 'theorems': [], 'solutions': []}
for short, (g, title, sig, args, nl, expl, target) in T.items():
    pre, files, opn = FILES[g]
    name = 'KTheoryExtra.' + short
    stmt = f'theorem {name} {sig} := by sorry'
    open(os.path.join(S, 'Theorems', f'Thm_KTheoryExtra_{short}.lean'), 'w').write(pre + stmt + '\n')
    imports = 'import Mathlib\n' + (f'import Definitions.{DEF}\n' if g == 'MK' else '')
    body = '\n'.join(body_of(f) for f in files)
    sol = imports + '\n' + body + '\n' + (f'open {opn} in\n' if opn else '') + \
        f'theorem solution {sig} :=\n  KTheoryExtra.{short}{args}\n'
    open(os.path.join(S, 'Solutions', f'Sol_KTheoryExtra_{short}.lean'), 'w').write(sol)
    man['theorems'].append({'theorem_name': name, 'theorem_title': title, 'preamble': pre,
      'formal_statement': stmt, 'natural_language_statement': nl, 'source': SRC, 'tags': TAGS,
      'env': ENV, 'private': False, 'statement_draft': False, 'is_target': target})
    man['solutions'].append({'theorem_name': name, 'file': f'Solutions/Sol_KTheoryExtra_{short}.lean',
      'proof_type': 'prove', 'explanation': expl + ' The solution uses only propext, Classical.choice and Quot.sound.',
      'imports_theorems': []})
json.dump(man, open(os.path.join(here, 'upload_manifest.json'), 'w'), indent=1, ensure_ascii=False)
print('ok', len(man['theorems']))
