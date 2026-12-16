# Translate overlap for B₃ sets

Rasmus Rahbek Østergaard's Lean proof (written with assistance from ChatGPT)
[`AdditiveCombinatorics/B3Overlap`](../../AdditiveCombinatorics/B3Overlap), cut into Prove2Me
items by `gen_manifest.py`. It builds on [`b3-rigidity`](../b3-rigidity): the statements use the
same definition bundle `Definitions.Def_B3Rigidity` (`B3Rigidity.IsB3`, identical to the source's
`B3Overlap.IsB3`), and the descriptions link to the B3Rigidity theorems.

* `staged/Definitions/Def_B3Overlap.lean`: `B3Overlap.MaxOverlap` (new).
  `Def_B3Rigidity.lean` is the already-published bundle, copied for the local build.
* `staged/Theorems/`: the statements of five theorems. `B3Overlap.isB3_iff` is left out, since it
  is `B3Rigidity.isB3_iff`.
* `staged/Solutions/`: for each, the source file with both definitions removed (they come from
  the imports, with `open B3Rigidity`), every lemma made private, and a final
  `theorem solution` with the exact type of the statement.

Each solution has the exact type of its statement (checked with `rfl`) and uses only `propext`,
`Classical.choice` and `Quot.sound`.

```sh
python3 gen_manifest.py                       # writes staged/ and upload_manifest.json
(cd staged && lake build)                     # Lean v4.33.1, Mathlib 0df444a
../tools/upload.py . --live                   # needs PROVE2ME_API_KEY
```

Upload status: uploaded on 16 December 2026; all five solutions accepted.

| Theorem | Prove2Me |
|---|---|
| `B3Overlap.overlap_bound` (target) | [page](https://prove2.me/theorems/16d821cd-19cd-5cfb-9602-077d06170bf3) |
| `B3Overlap.half_overlap` (target) | [page](https://prove2.me/theorems/e2b0b6a9-954d-5210-bca8-c763dba2fb36) |
| `B3Overlap.second_size_iff` (target) | [page](https://prove2.me/theorems/cfbf553e-7ca5-5efb-ad61-af9e4faee54c) |
| `B3Overlap.below_half` | [page](https://prove2.me/theorems/03628e50-f6a3-5d77-a0c3-77cd77ef1064) |
| `B3Overlap.noCollision` | [page](https://prove2.me/theorems/6f4e8968-fc18-55a1-8758-a90411b7bdb6) |
