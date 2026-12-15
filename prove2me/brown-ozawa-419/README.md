# Brown–Ozawa Proposition 4.1.9

[`BrownOzawaExtra/BrownOzawa419.lean`](../../BrownOzawaExtra/BrownOzawa419.lean) by Rasmus Rahbek Østergaard (written with
assistance from ChatGPT), cut into Prove2Me items with [`../tools`](../tools). Uploaded on 15 December
2026, all Proved, tagged `brown-ozawa`. It reuses the definitions and theorems of [`brown-ozawa-extra`](../brown-ozawa-extra) already on the platform.

Fixes after `generate.py`: `#print axioms` lines removed; stubs and solutions declare their universes
themselves (the platform compiles with `autoImplicit` off; `staged/lakefile.toml` now sets that too). The proposition419 stub and solution activate the bundle's local order instances with `attribute [local instance]`, and the amplify solution opens `BrownOzawa41.MatrixTest` for its private helpers.
`make_overrides.py` writes the statements, `finish_manifest.py` (after `metadata.py`) cites the book.

| Theorem | Prove2Me |
|---|---|
| `BrownOzawa41.MatrixTest.amplify` | [page](https://prove2.me/theorems/0d5566a4-0d81-57fe-9182-b72b77e7c578) |
| `BrownOzawa41.Regular.recovery` | [page](https://prove2.me/theorems/976735a5-35f5-5e27-b912-5d419c97934c) |
| `BrownOzawa41.Regular.separates` | [page](https://prove2.me/theorems/5e5553ad-f89d-56a1-befe-cfcb71c4d34f) |
| `BrownOzawa41.Regular.expectation_star` | [page](https://prove2.me/theorems/61f98982-0138-5f3f-8639-a32d0ad3e86a) |
| `BrownOzawa41.Regular.proposition419` | [page](https://prove2.me/theorems/31088ec3-37a0-53e3-bccf-9aec47b29a54) |
| `BrownOzawa41.Regular.equivariant` | [page](https://prove2.me/theorems/1917465f-17ce-5b6a-892d-dd50fae3361d) |
| `BrownOzawa41.Regular.faithful` | [page](https://prove2.me/theorems/c4cbaeed-c51a-5031-81cb-71dff15febc8) |
