# Wilson-type congruences for double, super- and hyperfactorials

`WilsonFactorials.lean`, written by Rasmus Rahbek Østergaard with assistance from ChatGPT, proves three results of
C. Aebi and G. Cairns, *Generalizations of Wilson's theorem for double-, hyper-, sub- and
superfactorials* ([arXiv:1302.3676](https://arxiv.org/abs/1302.3676)):

| Lean | Paper | Statement |
|---|---|---|
| `composite_double` | Theorem 6 | an odd composite n > 9 divides (n − 1)!! |
| `exception_nine` | Theorem 6 | 8!! ≡ 6 (mod 9), so the bound n > 9 is needed |
| `super_wilson` | Theorem 2 | sf(p − 1) ≡ (p − 1)!! (mod p) for every prime p, where sf(n) = 1! 2! ⋯ n! |
| `hyper_wilson` | Theorem 5 | H(p − 1) ≡ (−1)^((p−1)/2) (p − 1)!! (mod p) for every odd prime p, where H(n) = 1¹ 2² ⋯ nⁿ |

On the way it proves the reflection lemma a! b! ≡ (−1)^(a+1) (mod p) for a + b + 1 = p, and
H(n) · sf(n) = (n!)^(n+1). Everything is proved outright, with only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`; `exception_nine` uses none). These are known
results, so this adds a machine check rather than new mathematics.

Lean v4.33.1, Mathlib `0df444a` (Prove2Me's default environment):

```sh
lake exe cache get && lake build
```

The results are also on Prove2Me, all proved, as the
[`wilson-factorials`](../../prove2me/wilson-factorials) package.
