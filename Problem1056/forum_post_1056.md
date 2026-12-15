**Independent confirmation of A060427 a(15) = 34614961 and a(16) = 169916011 (Paul Lee's new terms)**

a(15) = 34614961 and a(16) = 169916011 were found by Paul Lee (OEIS A060427, Oct 30 2026; code, certificates and data at https://github.com/Paulee314/erdos1056). The computation below was done independently, with different code, and agrees with his results exactly, including the lists of primes with 15 and 16 equal factorials.

Let p = 34614961, which is prime. Exactly 16 values of m in [1, p−1] have the same factorial residue, m! ≡ 33919633 (mod p):

m₀,…,m₁₅ = 45566, 291444, 1119644, 3438999, 3614660, 4448849, 5767103, 11242336, 11684541, 12800791, 18784810, 19897411, 19969551, 23762668, 33505794, 34394461

So the 15 consecutive intervals Iᵢ = (mᵢ₋₁, mᵢ], for i = 1,…,15, each satisfy ∏_{n∈Iᵢ} n = mᵢ!/mᵢ₋₁! ≡ 1 (mod p).

**Minimality.** I scanned every prime p < 34614961, computing all of 1!,…,(p−1)! mod p and taking the largest multiplicity of a residue. No smaller prime has a residue repeated 16 or more times. As a check, the scan reproduces the known a(14) = 10428007 (15 equal factorials, value 8978998) as the only prime below 10428008 with 15 or more. The cost was about 3.5·10¹³ multiplications mod p, in C with OpenMP, on 4 cores for roughly 12 hours.

**Verification.** The count of 16 for p = 34614961 was confirmed by three separate programs: the optimized search, a plain C loop, and a plain Python loop with sympy for primality. Anyone can redo it in seconds:

```python
p, t, f, ms = 34614961, 33919633, 1, []
for m in range(1, p):
    f = f * m % p
    if f == t: ms.append(m)
print(len(ms), ms)
```

**Side data (a(16) search).** Every prime in (34614961, 122614962) was scanned; none has 17 equal factorials. These primes there have exactly 16: 61629773, 72575047, 92160031, 99586769, 102860507, 108986873, 110078699, 120970211. Separately, p = 169916011 has 17 values of m with m! ≡ 140320727 (mod p), matching OEIS a(16).

**Side data (below a(15)).** Below a(15), these primes have exactly 15 equal factorials (besides 10428007): 13976021, 16920511, 18463909, 20205343, 22161773, 24222313, 24976799, 26927543, 28259477, 29181541, 29329897, 30540997, 30558961, 30872957, 31059701, 32515243, 32663329, 33261439.

One of them connects to the recent tetrads note (Agustín-Aquino & Hernández Santiago, infinitely many primes with four factorials ≡ 1). For p = 26927543, there are 15 values of m with m! ≡ 1 (mod p):

1, 3117349, 9306221, 11603435, 11633857, 11664827, 13463771, 14111852, 15262715, 15293685, 15310232, 15324107, 17621321, 23810193, 26927541

They pair up under Wilson symmetry, m ↔ p−1−m, and (p−1)/2 is fixed.

This was computed with help from Claude (an AI assistant).
