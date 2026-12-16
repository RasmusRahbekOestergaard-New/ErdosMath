# A sharp sumset gap for B₃ sets

Rasmus Rahbek Østergaard's Lean proof (written with assistance from ChatGPT)
[`AdditiveCombinatorics/B3Rigidity`](../../AdditiveCombinatorics/B3Rigidity), cut into Prove2Me
items by `gen_manifest.py` (the file is short, so no declaration graph is needed).

* `staged/Definitions/Def_B3Rigidity.lean`: `B3Rigidity.IsB3`.
* `staged/Theorems/`: the statements of the four public theorems.
* `staged/Solutions/`: for each, the source file with the definition removed, every lemma made
  private, and a final `theorem solution` with the exact type of the statement.

Each solution has the exact type of its statement (checked with `rfl`) and uses only `propext`,
`Classical.choice` and `Quot.sound`.

```sh
python3 gen_manifest.py                       # writes staged/ and upload_manifest.json
(cd staged && lake build)                     # Lean v4.33.1, Mathlib 0df444a
../tools/upload.py . --live                   # needs PROVE2ME_API_KEY
```

Upload status: uploaded on 16 December 2026; all four solutions accepted.

| Theorem | Prove2Me |
|---|---|
| `B3Rigidity.rigidity` (target) | [page](https://prove2.me/theorems/55d6c1aa-af87-569f-a342-521b2d9c1b97) |
| `B3Rigidity.sharp` (target) | [page](https://prove2.me/theorems/596a061c-bbc9-5bf6-82dc-3d3b592888e5) |
| `B3Rigidity.translate_size` | [page](https://prove2.me/theorems/341df38f-c693-5051-b181-b93fe79fe035) |
| `B3Rigidity.isB3_iff` | [page](https://prove2.me/theorems/020642ca-79d8-5ae7-b71b-ed7eb48ed5f8) |
