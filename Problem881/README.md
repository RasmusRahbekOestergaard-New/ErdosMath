# Erdős Problem 881: status, a review, and the basic reductions in Lean

Erdős Problem 881 ([erdosproblems.com/881](https://www.erdosproblems.com/881)): let A ⊂ ℕ be an
asymptotic basis of order k such that A \ B is not a basis of order k for any infinite B ⊂ A.
Must some infinite B ⊂ A leave A \ B a basis of order k + 1?

**Settled by others in December 2026:** yes for k = 1 and k = 2 (Lee), no for every k ≥ 3
(Yan, arXiv 2612.11282; k = 17 earlier by Guillabert and Camelo, arXiv 2612.07791, with a Lean
proof). This folder is an exposition. `note.md` has the sources, and a review of an earlier
rejected write-up that claimed "no" for every k ≥ 2, showing where it breaks.

## What is proved in Lean

| Theorem | Statement |
|---|---|
| `Erdos881.private_target_criterion` | If A is a k-basis and every a ∈ A has infinitely many integers that are not sums of k + 1 elements of A \ {a}, then A is minimal in the sense of the problem and no infinite deletion leaves a (k + 1)-basis |
| `Erdos881.not_statement_of_private_targets` | So one such set disproves the statement |
| `Erdos881.order_one` | The answer is yes for k = 1 (delete the multiples of 4 above the threshold) |

```
'Erdos881.private_target_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos881.not_statement_of_private_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos881.order_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There is no `sorry` and no `native_decide`. The predicate `IsAsymptoticAddBasisOfOrder` is
formal-conjectures' `Set.IsAsymptoticAddBasisOfOrder` (all but finitely many n are sums of exactly k
elements), written in its equivalent sum form so the project needs only Mathlib. The construction of
a set with private targets, which is the hard part, is not done here.

## Build

```bash
MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4-master lake exe cache get
lake build
```

## Files

| File | Contents |
|---|---|
| `Erdos881/Basic.lean` | definitions, padding lemma, private-target criterion, the k = 1 case |
| `note.md` | status with sources, and the review of the rejected write-up |
