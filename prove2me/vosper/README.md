# Vosper's theorem

Rasmus Rahbek Østergaard's Lean proof (written with assistance from ChatGPT)
[`AdditiveCombinatorics/Vosper`](../../AdditiveCombinatorics/Vosper) of Vosper's theorem in ZMod p,
cut into Prove2Me items by hand (the file is short, so no declaration graph is needed).

* `staged/Definitions/Def_Vosper.lean`: `Vosper.progression` (the progression {a + i·d : i < n}).
* `staged/Theorems/Thm_Vosper_vosper.lean`: the statement of `Vosper.vosper`.
* `staged/Solutions/Sol_Vosper_vosper.lean`: the source file with the definition removed and the
  final theorem renamed to `solution`; its private helper definitions and lemmas stay in the solution.

The solution has the exact type of the statement and uses only `propext`, `Classical.choice` and
`Quot.sound`.

```sh
python3 gen_manifest.py                       # writes upload_manifest.json
(cd staged && lake build)                     # Lean v4.33.1, Mathlib 0df444a
../tools/upload.py . --live                   # needs PROVE2ME_API_KEY
```

Upload status: not yet uploaded.
