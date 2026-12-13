# Kloosterman sums in Lean

Not an Erdős problem. Every known result on primes in arithmetic progressions beyond level 1/2
(Bombieri–Friedlander–Iwaniec, Zhang, Polymath 8a, Maynard) rests on bounds for Kloosterman sums

> K(a, b; q) = ∑_{x ∈ (ℤ/q)ˣ} e((a x + b x⁻¹)/q), e(t) = exp(2πit).

Mathlib has Gauss and Jacobi sums but no Kloosterman sums. This folder is the first stage: the
definition, the elementary properties, the second and fourth moments, and Kloosterman's 1926
bound. The mathematics is classical and nothing here is new.

> **Theorem** (`norm_kloosterman_le_rpow`). For a prime p and (a, b) ≠ (0, 0) mod p,
> |K(a, b; p)| ≤ 2 p^{3/4}.

**Weil's bound |K(a, b; p)| ≤ 2√p is not proved here.** It is the bound the applications need,
and it is the next stage.

## What is in Lean

Everything is proved with no `sorry`, on top of Mathlib only.

[`Kloosterman/Basic.lean`](Kloosterman/Basic.lean), for every modulus q ≥ 1:

| Name | Statement |
|---|---|
| `kloosterman a b` | K(a, b; q), with Mathlib's `ZMod.stdAddChar` as e(·/q) |
| `kloosterman_comm` | K(a, b) = K(b, a) |
| `kloosterman_mul_unit` | K(au, b) = K(a, bu) for a unit u |
| `kloosterman_unit_eq` | K(u, b) = K(1, bu) for a unit u |
| `conj_kloosterman`, `kloosterman_im` | K(a, b) is real |
| `norm_kloosterman_le` | \|K(a, b; q)\| ≤ φ(q) |
| `kloosterman_zero_zero` | K(0, 0; q) = φ(q) |
| `kloosterman_zero_right` | K(a, 0; p) = −1 for a prime p and a ≠ 0 |

[`Kloosterman/Moments.lean`](Kloosterman/Moments.lean):

| Name | Statement |
|---|---|
| `sum_norm_sq_addChar` | Parseval in two variables: ∑_{a,b mod q} \|∑_s e((a u_s + b w_s)/q)\|² = q² · #{(s, t) : u_s = u_t, w_s = w_t} |
| `sum_norm_sq_kloosterman` | ∑_{a,b mod q} \|K(a, b; q)\|² = q² φ(q) |
| `fourCount q` | N(q), the number of units x₁, x₂, y₁, y₂ mod q with x₁ + x₂ = y₁ + y₂ and x₁⁻¹ + x₂⁻¹ = y₁⁻¹ + y₂⁻¹ |
| `sum_norm_pow_four_kloosterman` | ∑_{a,b mod q} \|K(a, b; q)\|⁴ = q² N(q) |
| `totient_mul_norm_pow_four_le` | φ(q) \|K(a, b; q)\|⁴ ≤ q² N(q) for a unit a |
| `fourCount_le` | N(p) ≤ 3(p − 1)² for a prime p |
| `norm_kloosterman_pow_four_le` | \|K(a, b; p)\|⁴ ≤ 3p³ for a prime p and (a, b) ≠ (0, 0) |
| `norm_kloosterman_le_rpow` | \|K(a, b; p)\| ≤ 2 p^{3/4} for a prime p and (a, b) ≠ (0, 0) |

```
'Kloosterman.sum_norm_pow_four_kloosterman' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kloosterman.fourCount_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kloosterman.norm_kloosterman_le_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(`Audit.lean` prints the axioms of the main theorems. All give the same three.)

## The proof

1. K(a, b)² is a sum of e((a(x + y) + b(x⁻¹ + y⁻¹))/q) over pairs of units, so by Parseval in
   both a and b the fourth moment over all a, b is q² N(q).
2. K(au, bu⁻¹) = K(a, b) for every unit u. If a is a unit, the φ(q) pairs (au, bu⁻¹) are
   distinct, so φ(q) |K(a, b)|⁴ is at most the full fourth moment.
3. For a prime p, a solution of the two equations has (x₁ + x₂)(y₁y₂ − x₁x₂) = 0. Either
   x₁ + x₂ = 0 = y₁ + y₂, or the pairs have the same sum and product and so {y₁, y₂} = {x₁, x₂}.
   This gives N(p) ≤ 3(p − 1)².
4. Hence (p − 1)|K(a, b; p)|⁴ ≤ 3p²(p − 1)², so |K|⁴ ≤ 3p³ and |K| ≤ 3^{1/4} p^{3/4}.

## What comes next

* Weil's bound 2√p, by Stepanov's method or by counting points on the curve y^p − y = ax + b/x.
* Twisted multiplicativity K(a, b; mn) = K(an̄, bn̄; m) K(am̄, bm̄; n) and prime-power moduli,
  which give the bound for every modulus.
* Incomplete Kloosterman sums by completion, the form used by Zhang and Polymath 8a.

## Building

```
lake exe cache get
lake build
lake env lean Audit.lean
```

## References

* H. D. Kloosterman, *On the representation of numbers in the form ax² + by² + cz² + dt²*,
  Acta Math. 49 (1926), 407–464.
* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. USA 34 (1948), 204–207.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, ch. 11.
