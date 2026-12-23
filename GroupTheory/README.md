# Theorems from finite group theory

Not an Erdős problem. Lean formalisations of classical results on small finite groups that, as far
as we could find, are not in Mathlib. They build on Mathlib's Sylow theory, its Z-groups
(`IsZGroup`, all Sylow subgroups cyclic) and Schur–Zassenhaus.

No `sorry` and no `native_decide`; every theorem uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`. Build with `lake exe cache get && lake build`
(Lean 4.33.1, the same Mathlib commit as the other folders). All declarations live in the
namespace `GroupTheoryExtra`.

## Cyclic numbers (`CyclicNumbers.lean`)

| Result | Declaration | Content |
|---|---|---|
| Szele (1947), sufficiency | `isCyclic_of_coprime_totient` | a finite group of order `n` with `gcd(n, φ(n)) = 1` is cyclic |
| Szele (1947), necessity | `exists_not_isCyclic_of_not_coprime_totient` | if `n > 0` and `gcd(n, φ(n)) ≠ 1`, some group of order `n` is not cyclic |
| **Szele's theorem** | `forall_isCyclic_iff_coprime_totient` | for `n > 0`: every group of order `n` is cyclic iff `gcd(n, φ(n)) = 1` |
| groups of order `pq` | `isCyclic_of_card_eq_prime_mul_prime` | primes `p < q` with `p ∤ q − 1`: every group of order `pq` is cyclic (e.g. 15, 33, 35, 51) |
| — | `exists_not_isCyclic_card_eq_prime_mul_prime` | if `p ∣ q − 1`, there is a non-abelian group of order `pq` |

Sufficiency: `gcd(n, φ(n)) = 1` forces `n` squarefree, so `G` is a Z-group, and Mathlib writes a
Z-group as a semidirect product `N ⋊ H` of cyclic groups. The action `H → Aut(N)` has image of
order dividing both `|H|` and `|Aut N| = φ(|N|)`, which both divide `n` and `φ(n)` respectively, so
it is trivial; then `G` is abelian with exponent `|G|`, hence cyclic. Necessity: a prime `p`
dividing `n` and `φ(n) = ∏ q^(k−1)(q − 1)` gives either `p² ∣ n`, and the group
`C_p × C_p × C_{n/p²}` has exponent dividing `n/p`, or a prime `q ∣ n` with `p ∣ q − 1`, and
`(C_q ⋊ C_p) × C_{n/pq}` is non-abelian, with `C_p` an order-`p` subgroup of `Aut(C_q)`.

## Groups of order `2p` (`OrderTwoP.lean`)

| Result | Declaration | Content |
|---|---|---|
| presentation of `D_n` | `dihedralLift` | `a`, `b` with `aⁿ = 1`, `b² = 1`, `bab = a⁻¹` give a homomorphism `DihedralGroup n →* G`, `r i ↦ a^i`, `sr i ↦ b a^i` |
| — | `dihedralLift_injective` | it is injective when `a` has order `n` and `b ∉ ⟨a⟩` |
| **groups of order 2p** | `isCyclic_or_nonempty_mulEquiv_dihedralGroup` | for an odd prime `p`, a group of order `2p` is cyclic or isomorphic to `DihedralGroup p` |

Proof: Cauchy gives `a` of order `p` and `b` of order 2. `⟨a⟩` has index 2, so it is normal and
`b a b⁻¹ = a^k` with `k² ≡ 1 (mod p)`, so `k ≡ ±1`. If `k ≡ 1`, `ab` has order `2p`; if `k ≡ −1`,
`dihedralLift` is an injective map between groups of the same order.
