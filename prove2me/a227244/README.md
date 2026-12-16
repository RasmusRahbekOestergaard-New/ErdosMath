# OEIS A227244: Wu's Conjectures 1–4

Rasmus Rahbek Østergaard's Lean proof (written with assistance from ChatGPT)
[`OEIS/A227244`](../../OEIS/A227244), cut into Prove2Me items by `gen_manifest.py`. No definitions
are needed: every statement is written out with `Nat.minFac` of
(2^(2^k) + 1) * 2^(2^(2^k)) − 1.

* `staged/Theorems/`: the statements of `A227244.conjecture1` to `conjecture4`, `third_complete`,
  `fourth_complete` (targets) and `divisor_table`.
* `staged/Solutions/`: for each, the source file without its `#print axioms` lines, every theorem
  made private, and a final `theorem solution` with the exact type of the statement. The kernel
  `decide` certificate is in every solution; each one checks in about 12 seconds locally.

Each solution has the exact type of its statement (checked with `rfl`) and uses only `propext`,
`Classical.choice` and `Quot.sound`.

```sh
python3 gen_manifest.py                       # writes staged/ and upload_manifest.json
(cd staged && lake build)                     # Lean v4.33.1, Mathlib 0df444a
../tools/upload.py . --live                   # needs PROVE2ME_API_KEY
```

Upload status: uploaded on 16 December 2026; all seven solutions accepted.

| Theorem | Prove2Me |
|---|---|
| `A227244.conjecture1` (target) | [page](https://prove2.me/theorems/80c4ff48-42eb-59fd-b0b7-7ecc3dcca4a6) |
| `A227244.conjecture2` (target) | [page](https://prove2.me/theorems/fd3e5f72-41d8-58b5-a5ca-b0fc3a2dbde6) |
| `A227244.conjecture3` (target) | [page](https://prove2.me/theorems/64ecd701-3a33-5772-ac8a-b18932cbc318) |
| `A227244.conjecture4` (target) | [page](https://prove2.me/theorems/585c854e-59cb-5c0c-a18e-8064f24f22b2) |
| `A227244.third_complete` (target) | [page](https://prove2.me/theorems/b49fd82d-7865-55f1-8a24-591ad3fe01cf) |
| `A227244.fourth_complete` (target) | [page](https://prove2.me/theorems/32dec116-be41-54df-b5af-801fd96fa1c6) |
| `A227244.divisor_table` | [page](https://prove2.me/theorems/30c1f521-a3f3-5fda-9c3f-8e401299362d) |
