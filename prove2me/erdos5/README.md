# Erdős Problem 5 on Prove2Me

The Lean proofs of [`Problem5/`](../../Problem5) (0 ∈ S, ∞ ∈ S, S has positive Lebesgue measure,
and Selberg's bound for prime pairs), cut into Prove2Me items. Tag `erdos-5`, default environment
(Lean v4.33.1, Mathlib `0df444a`).

## The port (`port/`)

`Problem5/` is built on Lean v4.33.0-rc1 with Mathlib `288f16d`, and imports two outside
projects: PrimeNumberTheoremAnd's Selberg sieve and this repository's `BoundedGaps/` (which needs
AxiomMath's PrimeGapsLib). Prove2Me only allows imports of Mathlib and of items already on the
site, so `port/` is a copy of `Problem5/Erdos5` on the platform's versions, with these changes:

* `TwinSieve.lean` imports the Prove2Me bundles `Sieve_AuxResults_defs`, `Sieve_Basic_defs`,
  `Sieve_Selberg_defs`, `Sieve_SelbergBounds_defs` and the Proved theorem
  `SelbergSieve.selberg_bound_simple` (all PrimeNumberTheoremAnd, © Arend Mellendijk, Apache 2.0)
  instead of PrimeNumberTheoremAnd itself. Copies of these files are in `port/Definitions` and
  `port/Theorems`, fetched from the site.
* `SieveAux.lean` is new: the lemmas of PrimeNumberTheoremAnd's `SelbergBounds.lean` and
  `AuxResults.lean` that the site's bundles leave out (`prime_dvd_primorial_iff`,
  `CompletelyMultiplicative.isMultiplicative`, `selbergBoundingSum_ge_sum_div` with its helpers,
  `log_le_sum_inv`), copied unchanged except for the namespace `Erdos5.SieveAux` and three lemma
  names that moved in Mathlib (`inv_antitoneOn_Icc_right`, `Nat.le_ceil`,
  `Nat.ceil_le_floor_add_one`).
* `Zero.lean` deduces `frequently_prime_gap_le_246` from the Proved Prove2Me theorem
  `BoundedPrimeGap.bounded_prime_gap_246_v2` (by loader3229, Polymath 8b's H₁ ≤ 246) instead of
  importing `BoundedGaps/`. The deduction (about 20 lines) is new.

Nothing else changed. `port/Audit.lean` prints the axioms of the headline theorems: only
`propext`, `Classical.choice`, `Quot.sound`, plus `sorryAx` from the two imported Prove2Me
statements (which are Proved on the site).

## Checks

`tools/validate.py`: definitions 20/20 identical, statements 57/57 identical, solutions 57/57
prove their stub with the standard axioms.

```sh
(cd port && lake exe cache get && lake build)
../tools/extract.sh port Erdos5 'Erdos5' graph.jsonl
python3 ../tools/generate.py config.json
cp port/Definitions/*.lean staged/Definitions/ && cp port/Theorems/*.lean staged/Theorems/
(cd staged && lake build)
python3 ../tools/validate.py config.json
python3 ../tools/metadata.py config.json
```

The tools needed one change for this package: `generate.py` keeps a source file's imports of
`Definitions.*` and `Theorems.*` modules next to `import Mathlib`.

## On Prove2Me

Uploaded on 21 December 2026; all 57 theorems are Proved (checked one by one with
`GET /theorems/:id`). Headline theorems (pages at `https://prove2.me/theorems/<id>`):

* `Erdos5.erdos_5.variants.goldston_pintz_yildirim`: c0d34aae-2406-55bc-98a2-504c645f383c
* `Erdos5.erdos_5.variants.westzynthius`: 43c584a8-2073-5186-ac83-a0c6dbd85cbd
* `Erdos5.erdos_5.variants.erdos_ricci`: 64ce4a6c-9ce3-5cce-9353-0071d95977c8
* `Erdos5.ofReal_le_volume_limitPointSet_inter`: a008f980-f8c9-53c5-ab8d-cb1886bc4175
* `Erdos5.card_prime_pairs_le_explicit`: c5728a48-b701-563a-b100-0c2cb3fed228
* `Erdos5.frequently_le_normalizedGap`: e83d8cd2-4efd-57da-89eb-00d4c485377d
