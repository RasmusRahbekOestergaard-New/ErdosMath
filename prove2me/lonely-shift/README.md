# Lonely Runner: moving off a rational grid

Rasmus Rahbek Østergaard's Lean file (written with assistance from ChatGPT)
[`LonelyRunner/LonelyShift`](../../LonelyRunner/LonelyShift), a conditional criterion for the
integer-speed Lonely Runner problem, cut into Prove2Me items by `gen_manifest.py`. It does not prove
a new case of the conjecture; see the source README for what it does and does not give.

* `staged/Definitions/Def_LonelyShift.lean`: `LonelyShift.Lonely`, `LonelyShift.cls` and
  `LonelyShift.exampleSpeeds`.
* `staged/Theorems/`: the statements of the eleven public theorems.
* `staged/Solutions/`: for each, the source file with the definitions removed (they come from the
  import), every theorem made private, and a final `theorem solution` with the exact type of the
  statement.

Every solution uses only `propext`, `Classical.choice` and `Quot.sound`.

```sh
python3 gen_manifest.py                       # writes staged/ and upload_manifest.json
(cd staged && lake build)                     # Lean v4.33.1, Mathlib 0df444a
../tools/upload.py . --live                   # needs PROVE2ME_API_KEY
```

Upload status: uploaded on 16 December 2026 (public, tag `lonely-runner`); all eleven solutions
accepted. The descriptions credit the work to Rasmus Østergaard with assistance from ChatGPT and say
that it is a conditional criterion, not a new case of the conjecture.

| Theorem | Prove2Me |
|---|---|
| `LonelyShift.coverage` (target) | [page](https://prove2.me/theorems/966b8cfd-00ea-5904-8ee7-2ae14790648a) |
| `LonelyShift.endpoint` (target) | [page](https://prove2.me/theorems/dfefd441-26d5-5948-855d-538970fc99a3) |
| `LonelyShift.smallPrime` (target) | [page](https://prove2.me/theorems/a9f418f8-bf24-5a00-bbb7-77fa1ddf669f) |
| `LonelyShift.sixteen` (target) | [page](https://prove2.me/theorems/9cabfacb-a57d-51a8-85c1-a34b18fa8bd5) |
| `LonelyShift.example_grid` (target) | [page](https://prove2.me/theorems/d9f1e9bd-3776-5902-aa9b-3bcbce5848a1) |
| `LonelyShift.example_lonely` (target) | [page](https://prove2.me/theorems/abef1438-c7da-555c-bb94-8a20143c690e) |
| `LonelyShift.witness` | [page](https://prove2.me/theorems/30520500-1f97-5171-9877-5c003866c161) |
| `LonelyShift.obstruction` | [page](https://prove2.me/theorems/9f19c53c-2c04-5365-88bb-cde92a840701) |
| `LonelyShift.endpoint_injective` | [page](https://prove2.me/theorems/ad76702e-fb60-5b98-b193-e31e5eb9f8f6) |
| `LonelyShift.pivot` | [page](https://prove2.me/theorems/3123128e-41aa-57b9-b178-82e728f0907b) |
| `LonelyShift.all_pivots` | [page](https://prove2.me/theorems/503792b9-1daf-54d7-ba32-5c92ba86e500) |
