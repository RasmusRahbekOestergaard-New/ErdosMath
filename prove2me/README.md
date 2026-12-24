# Packages for Prove2Me

This folder holds results from this repository, cut into the form that
[Prove2Me](https://prove2.me) accepts. All the packages below have been uploaded, and every
theorem in them shows as Proved on the site.

Prove2Me stores a project as three kinds of item:

* **Definitions**: Lean files with `def`s (one bundle per source module), imported as
  `Definitions.Def_<name>`.
* **Theorems**: one statement each (`preamble` + `theorem <name> ... := by sorry`), imported as
  `Theorems.Thm_<name with dots replaced by _>`.
* **Solutions**: one file per theorem that proves it as `theorem solution`, importing the
  definitions and the statements of the other theorems it uses.

The tools follow Prove2Me's guide for uploading a full project
(<https://prove2.me/references/upload_full_project.md>): the declaration graph is read from the
compiled project, and every file is made by deleting declarations from the original sources,
never by retyping them.

## Packages

| Folder | Result | Targets | Items |
|---|---|---|---|
| [`siegel-walfisz/`](siegel-walfisz) | Siegel, Siegel–Walfisz and Bombieri–Vinogradov, from [`ElliottHalberstam/`](../ElliottHalberstam) | `siegel`, `siegelWalfisz`, `bombieriVinogradov`, `bombieriVinogradovPsi` | 23 definition bundles, 160 theorems |
| [`rudin/`](rudin) | Rudin's theorem under CH (Erdős Problem 910), from [`Problem910/`](../Problem910) | `Erdos910.Rudin.rudin_CH` (the formal-conjectures statement `erdos_910.variants.rudin_CH`) | 22 definition bundles, 128 theorems |
| [`holland-leinhardt/`](holland-leinhardt) | Holland–Leinhardt means, variances and covariances of subgraph counts, from [`HollandLeinhardt/`](../HollandLeinhardt) | `integral_H_eq`, `variance_H`, `covariance_H`, dyad and triad versions | 3 definition bundles, 19 theorems |
| [`bdh/`](bdh) | Barban–Davenport–Halberstam, from [`ElliottHalberstam/`](../ElliottHalberstam) | `barbanDavenportHalberstam`, `barbanDavenportHalberstam_range` | 1 new definition bundle, 18 new theorems (reuses 11 theorems and 5 bundles of `siegel-walfisz`) |
| [`three-primes/`](three-primes) | Vinogradov's three-primes theorem and the prime number theorem with error term, from [`ThreePrimes/`](../ThreePrimes) | `ThreePrimes.threePrimes`, `ThreePrimes.pnt` | 15 new definition bundles, 86 new theorems (reuses 14 theorems and 9 bundles of `siegel-walfisz` and `bdh`) |
| [`erdos1056/`](erdos1056) | A k = 15 witness for Erdős Problem 1056 (p = 34614961, from [`Problem1056/`](../Problem1056)), written directly rather than cut from a project; see its README | `witness_k15`, `erdos_1056_k15`, `noll_simmons_k16` | 1 definition bundle, 49 theorems (43 are pieces of one kernel computation) |
| [`wilson-factorials/`](wilson-factorials) | Wilson-type congruences for double, super- and hyperfactorials (Aebi–Cairns, Theorems 2, 5, 6), from [`FactorialProducts/WilsonFactorials/`](../FactorialProducts/WilsonFactorials), written directly; see its README | `composite_double`, `super_wilson`, `hyper_wilson` | 1 definition bundle, 6 theorems |
| [`vosper/`](vosper) | Vosper's theorem (the equality case of Cauchy–Davenport in ZMod p), from [`AdditiveCombinatorics/Vosper/`](../AdditiveCombinatorics/Vosper), written directly; see its README | `Vosper.vosper` | 1 definition bundle, 1 theorem |
| [`b3-rigidity/`](b3-rigidity) | Sharp sumset gap for B₃ sets of integers, from [`AdditiveCombinatorics/B3Rigidity/`](../AdditiveCombinatorics/B3Rigidity), written directly; see its README | `B3Rigidity.rigidity`, `B3Rigidity.sharp` | 1 definition bundle, 4 theorems |
| [`b3-overlap/`](b3-overlap) | Translate overlap for B₃ sets: the overlap bound, exact attainability iff m ≤ 2k, and the partners at the second smallest sumset size, from [`AdditiveCombinatorics/B3Overlap/`](../AdditiveCombinatorics/B3Overlap), written directly; see its README | `B3Overlap.overlap_bound`, `B3Overlap.half_overlap`, `B3Overlap.second_size_iff` | 1 new definition bundle, 5 theorems (reuses the `b3-rigidity` definition) |
| [`brown-ozawa-extra/`](brown-ozawa-extra) | Brown–Ozawa Theorem 2.6.8 (Følner direction), Proposition 3.3.7 and Section 4.1, from [`BrownOzawaExtra/`](../BrownOzawaExtra) | `folner_to_net`, `universal`, `commuting`, `faithful`, `FourierModel.faithful_iff`, ... | 3 definition bundles, 18 theorems |
| [`brown-ozawa-419/`](brown-ozawa-419) | Brown–Ozawa Proposition 4.1.9, the canonical expectation on the reduced crossed product, from [`BrownOzawaExtra/`](../BrownOzawaExtra) | `Regular.proposition419` | 1 definition bundle, 7 theorems (reuses `brown-ozawa-extra`) |
| [`brown-ozawa-517/`](brown-ozawa-517) | Brown–Ozawa Theorem 5.1.7, amenable-action conditions, from [`BrownOzawaExtra/`](../BrownOzawaExtra) | `compact_iff_beta`, `compact_iff_approx` | 1 definition bundle, 6 theorems |
| [`a227244/`](a227244) | Wu's Conjectures 1–4 on OEIS A227244, with the exact values on the excluded classes, from [`OEIS/A227244/`](../OEIS/A227244), written directly; see its README | `A227244.conjecture1` … `conjecture4`, `A227244.third_complete`, `A227244.fourth_complete` | 7 theorems (each solution carries the kernel `decide` certificate) |
| [`a248802/`](a248802) | Wu's Conjecture 7 on OEIS A248802, with the value 1399 on the excluded class, from [`OEIS/A248802/`](../OEIS/A248802), written directly; see its README | `WuSeven.exact_minFac`, `WuSeven.conjecture_seven` | 2 theorems (the first solution carries the kernel `decide` certificate) |
| [`a111869/`](a111869) | Corneth's three conjectures on OEIS A111869 (least k with n² \| C(2k,k)), with both prime-power thresholds and a(96) = 1023, from [`OEIS/A111869/`](../OEIS/A111869), written directly; see its README | `A111869.conjecture1`, `conjecture2`, `conjecture3` | 6 theorems |
| [`complex-analysis/`](complex-analysis) | Casorati–Weierstrass, injective entire functions are affine, Schwarz–Pick, minimum modulus, poles and proper entire maps, Rouché, Picard, Schwarz reflection, and more, from [`ComplexAnalysis/`](../ComplexAnalysis), cut by `cut.py`; see its README | `ComplexAnalysisExtra.casorati_weierstrass`, `injective_entire_iff_affine`, `schwarz_pick`, ... | 28 theorems, plus a solution of `QubitFreqSensing.theorem_5_4` |
| [`lonely-shift/`](lonely-shift) | A conditional criterion for the Lonely Runner problem at a prime modulus k < q ≤ 2k, with a sixteen-runner test and an example where the method fails, from [`LonelyRunner/LonelyShift/`](../LonelyRunner/LonelyShift), written directly; see its README | `LonelyShift.coverage`, `endpoint`, `smallPrime`, `sixteen`, `example_grid`, `example_lonely` | 1 definition bundle, 11 theorems |
| [`kloosterman/`](kloosterman) | Kloosterman sums: they are real, the trivial bound, Kloosterman's bound and the mean square, from [`Kloosterman/`](../Kloosterman) | `norm_kloosterman_le_rpow`, `sum_norm_sq_kloosterman`, ... | 2 definition bundles, 11 theorems |
| [`augmented-rank/`](augmented-rank) | The augmented rank criterion (ordinary and symbolic powers), from [`AugmentedRank/`](../AugmentedRank) | `pow_eq_symbolicPow_of_le_card`, `pow_eq_symbolicPow_of_le_dim` | 3 definition bundles, 14 theorems |
| [`erdos111/`](erdos111) | Erdős Problem 111: the formal-conjectures and the PLASMA statements are equivalent, from [`Problem111/`](../Problem111) | `fc_erdos_111_of_plasma`, `plasma_erdos_111_of_fc` | 1 definition bundle, 9 theorems |
| [`erdos128/`](erdos128) | Erdős Problem 128: reductions and the Grötzsch-graph case, from [`Problem128/`](../Problem128) | `exists_half_le_strong`, `grotzsch_Hstar`, ... | 5 definition bundles, 32 theorems |
| [`erdos307/`](erdos307) | Erdős Problem 307: the lemmas of the computer search, from [`Problem307/`](../Problem307) | `kill_jacobi`, `tail_bound`, ... | 1 definition bundle, 6 theorems (`card_ge_60` is left out: it uses `native_decide`) |
| [`erdos488/`](erdos488) | Erdős Problem 488: the statement is false, from [`Problem488/`](../Problem488) | `not_statement` | 4 definition bundles, 13 theorems |
| [`erdos528/`](erdos528) | Erdős Problem 528: bounds on the connective constant, from [`Problem528/`](../Problem528) | `erdos_528_known`, `connectiveConstant_le_root`, ... | 1 definition bundle, 8 theorems |
| [`erdos881/`](erdos881) | Erdős Problem 881: a reduction of the negative answer to one set with private targets, from [`Problem881/`](../Problem881) | `not_statement_of_private_targets`, `order_one`, `mono` | 1 definition bundle, 4 theorems |
| [`erdos1182/`](erdos1182) | Erdős Problem 1182: bounds on F, from [`Problem1182/`](../Problem1182) | `F_ge_pred`, `F_lt_choose` | 1 definition bundle, 12 theorems |
| [`erdos617/`](erdos617) | Erdős Problem 617 for r = 6, with the case of Brooks's theorem it uses, from [`Problem617/`](../Problem617) (r = 8 and r = 9 are left out: they rest on finite hypotheses) | `statement_six`, `erdos617_six`, `brooksSix`, `T31`, `P3`, `Q19`, `P4`, `H25`, `P_ge_58`, `SimpleGraph.colorable_of_maxDegree_le_of_cliqueFree` | 5 definition bundles, 46 theorems |
| [`wasserman-faust/`](wasserman-faust) | Dyad-census means, variances and covariances from Wasserman and Faust, *Social Network Analysis*, from [`WassermanFaust/`](../WassermanFaust) | `mean_mutual`, `variance_asym`, `covariance_mutual_null`, ... | 4 new definition bundles, 34 theorems (reuses `holland-leinhardt`) |
| [`eh-structure/`](eh-structure) | The Elliott–Halberstam conjecture: equivalent forms (π, ϑ, ψ, primitive and large-conductor characters, off-diagonal tails, exceptional moduli), the Friedlander–Granville endpoint and the PrimeGapsLib Bombieri–Vinogradov bridge, from [`ElliottHalberstam/`](../ElliottHalberstam) | `elliottHalberstamConjecture_iff_offDiagonalTail`, `friedlanderGranvilleStatement`, ... | 12 new definition bundles, 53 theorems (reuses `siegel-walfisz` and `bdh`; the conditional `level0500x_of_fourth` results are left out) |
| [`erdos5/`](erdos5) | Erdős Problem 5: 0 ∈ S (from bounded gaps), ∞ ∈ S (Westzynthius) and S has positive measure (Erdős–Ricci), with Selberg's bound for prime pairs, from [`Problem5/`](../Problem5) ported to the platform's Lean and Mathlib in [`erdos5/port`](erdos5/port); see its README | `erdos_5.variants.goldston_pintz_yildirim`, `westzynthius`, `erdos_ricci`, `card_prime_pairs_le_explicit`, ... | 7 definition bundles, 57 theorems (reuses the Prove2Me items `Sieve_*_defs`, `SelbergSieve.selberg_bound_simple` and `BoundedPrimeGap.bounded_prime_gap_246_v2`) |
| [`group-theory/`](group-theory) | Frobenius's theorem on solutions of xⁿ = 1, Szele's theorem on cyclic numbers, groups of order pq and groups of order 2p, from [`GroupTheory/`](../GroupTheory), written directly; see its README | `GroupTheoryExtra.frobenius`, `forall_isCyclic_iff_coprime_totient`, `isCyclic_of_card_eq_prime_mul_prime`, `isCyclic_or_nonempty_mulEquiv_dihedralGroup` | 8 theorems |
| [`k-theory/`](k-theory) | K₁ of a field (GLₙ(F)ᵃᵇ ≅ Fˣ), Steinberg symbols on finite fields, basic Milnor K-theory on `Def_MilnorConjecture_MilnorK`, from [`KTheory/`](../KTheory), cut by `gen_manifest.py`; see its README | `KTheoryExtra.exists_abelianization_mulEquiv_units`, `steinberg_symbol_eq_zero_of_finite`, `milnorK_eq_zero_of_finite`, ... | 15 theorems |

A package can reuse items that an earlier package already uploaded: `"published"` in
`config.json` lists those packages. Their definition bundles and theorem statements are imported
as they are instead of being generated again, and `validate.py` checks that every reused item
still matches the source. `"prefixes"` lets a package draw on several source projects
(`three-primes` uses both `ThreePrimes` and `ElliottHalberstam`).

Each package has

* `config.json`: source project, targets and names;
* `graph.jsonl`: the declaration graph of the source project;
* `staged/`: the generated `Definitions/`, `Theorems/` and `Solutions/` files and a Lake project
  that builds them (same Lean and Mathlib as Prove2Me's default environment, v4.33.1 with Mathlib
  `0df444a`);
* `overrides.json`: hand-written titles and statements for the main theorems;
* `staged/renames.json` (when present): names changed to plain ASCII;
* `upload_manifest.json`: every API payload in upload order.

## Checks

`tools/validate.py` compares the package with the original project:

* every definition has the same type and body (`pp.all`);
* every theorem statement is identical to the original one (`pp.all`, universes included);
* every solution proves exactly its statement (`solution` and the stub have equal types), has no
  `sorry`, does not import its own target, and uses only `propext`, `Classical.choice`,
  `Quot.sound` (plus `sorryAx` from the imported statements of other theorems, which the platform
  allows and which disappears once those theorems are proved).

| Package | Definitions identical | Statements identical | Solutions check |
|---|---|---|---|
| `siegel-walfisz` | 48/48 | 160/160 | 160/160 |
| `rudin` | 219/219 | 128/128 | 128/128 |
| `holland-leinhardt` | 14/14 | 19/19 | 19/19 |
| `bdh` | 4/4 | 18/18 | 18/18 |
| `three-primes` | 30/30 | 86/86 | 86/86 |

Reused items that still match the source: 17/17 in `bdh`, 35/35 in `three-primes`, 42/42 in `eh-structure`.

The packages after `three-primes` in the table above passed the same three checks in full.

(Definition counts include theorems that live inside definition bundles: `@[simp]` lemmas,
theorems used inside statements, and theorems used by definitions.) Here the slowest solution
compiles in about 12 s and the slowest file, a `rudin` definition bundle, in about 30 s, both
with `import Mathlib` included.

## Reproducing

```sh
cd ElliottHalberstam && lake build                      # the source project
# 1. declaration graph
prove2me/tools/extract.sh ElliottHalberstam ElliottHalberstam '`ElliottHalberstam' prove2me/siegel-walfisz/graph.jsonl
# 2. generate, build, check, write the manifest
cd prove2me/siegel-walfisz
python3 ../tools/generate.py config.json
../tools/setup_staged.sh staged && (cd staged && lake build)
python3 ../tools/validate.py config.json
python3 ../tools/metadata.py config.json
# 3. dry run of the upload (sends nothing)
python3 ../tools/upload.py .
```

The live upload is `upload.py . --live` with `PROVE2ME_API_KEY` set (kept in the environment,
never in the repository). It sends independent items in parallel, eight at a time.

## Before uploading

* Every theorem and definition has a hand-written title and statement in `overrides.json`
  (KaTeX, variables explained, the main formula in display math, and a one-line _Role_). All
  3412 formulas render without errors in KaTeX. Uploaded items cannot be edited, so read
  them once more before publishing.
* `upload.py` follows the upload playbook in
  [prove2me/prove2me_workspace](https://github.com/prove2me/prove2me_workspace)
  (`references/upload_full_project.md`): `submit-problem` and `submit-definition` answer with
  `jobs[].job_id`, which is polled at `/publish-jobs/:id`; job and submission ids are saved in
  `upload_state.json` before polling, so an interrupted run resumes without resubmitting;
  `ERROR` jobs are resubmitted, `FAILED` stops the run, and a `429` waits and retries.
* Names with primes, subscripts or Greek letters were renamed, because Prove2Me only accepts
  plain ASCII names. In `siegel-walfisz` there are three, set in `config.json`
  (`norm_sum_typeI'_le` → `norm_sum_typeI_le_aux`, `norm_sum_mul_le_abel'` →
  `norm_sum_mul_le_abel_aux`, `exists_norm_LSeries_char_le₀` → `exists_norm_LSeries_char_le_zero`).
  In `rudin` they are generated (`end₀` → `end0`, `φ_add` → `phi_add`, `foo'` → `foo_prime`, ...)
  and listed in `staged/renames.json`. The validator applies the same renames to the original
  before comparing.
* Definitions used only inside proofs (three in `rudin`, such as `Plane.rudinContinuum`) are not
  uploaded as definitions. They are copied into the solutions that use them, like the inlined
  helper lemmas.
* Most files start with `import Mathlib`, because seven source files do. Prove2Me recommends
  narrower imports to avoid timeouts. Compile times here are small, so this is probably fine.
