# OEIS A111869: Corneth's conjectures

Rasmus Rahbek Østergaard's Lean proof (written with assistance from ChatGPT)
[`OEIS/A111869`](../../OEIS/A111869), cut into Prove2Me items by `gen_manifest.py`. No definitions
are needed: every statement is written out with `IsLeast` (or a plain lower bound) over
{k | 0 < k ∧ m ∣ Nat.centralBinom k}.

* `staged/Theorems/`: the statements of `A111869.conjecture1`, `conjecture2`, `conjecture3`
  (targets), the two prime-power thresholds and `example96`.
* `staged/Solutions/`: for each, the source file without its `#print axioms` lines, its namespace
  renamed to `A111869Proof` (so no solution declares its target's name), a two-line bridge from the
  source's `firstIndex` to `IsLeast`, and a final `theorem solution` with the statement's type.

Every solution uses only `propext`, `Classical.choice` and `Quot.sound`, and checks in a few
seconds.

```sh
python3 gen_manifest.py                       # writes staged/ and upload_manifest.json
(cd staged && lake build)                     # Lean v4.33.1, Mathlib 0df444a
../tools/upload.py . --live                   # needs PROVE2ME_API_KEY
```

Upload status: uploaded on 16 December 2026; all six solutions accepted.

| Theorem | Prove2Me |
|---|---|
| `A111869.odd_prime_power_threshold` | [page](https://prove2.me/theorems/8b078a46-10e9-5314-b7ce-f9f7de47e573) |
| `A111869.binary_threshold` | [page](https://prove2.me/theorems/963d8455-5be3-5d5f-bf9d-af1cb6360c7e) |
| `A111869.conjecture1` (target) | [page](https://prove2.me/theorems/aa8877f0-c2eb-5fe3-919b-d1076d0af272) |
| `A111869.conjecture2` (target) | [page](https://prove2.me/theorems/03963a2c-8468-5f72-91a5-5d3c93e24efa) |
| `A111869.conjecture3` (target) | [page](https://prove2.me/theorems/17fe5652-c286-598d-9f01-a1e468de9f1e) |
| `A111869.example96` | [page](https://prove2.me/theorems/c903589f-6dd3-5d6a-ada9-047e16f274e8) |
