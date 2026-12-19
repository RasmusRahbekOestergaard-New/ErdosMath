"""Numerical check of the hyper-Kloosterman bound |Kl3(a; p)| <= 3p (Deligne).

Kl3(a; p) = sum over units x, y mod p of e((x + y + a/(x y))/p), as in Deligne/HyperKloosterman.lean.
Usage: python3 check_kl3.py [max_prime]
"""
import sys
import numpy as np


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def kl3_all(p):
    """Return the array Kl3(a; p) for a = 0..p-1."""
    e = np.exp(2j * np.pi * np.arange(p) / p)
    # Kl2-type inner sum: S(c) = sum_y e((y + c/y)/p), for every c.
    inv = np.zeros(p, dtype=np.int64)
    for y in range(1, p):
        inv[y] = pow(y, -1, p)
    ys = np.arange(1, p)
    S = np.array([e[(ys + c * inv[ys]) % p].sum() for c in range(p)])
    # Kl3(a) = sum_x e(x/p) * S(a / x).
    xs = np.arange(1, p)
    return np.array([(e[xs] * S[(a * inv[xs]) % p]).sum() for a in range(p)])


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    worst = 0.0
    for p in primes_upto(n):
        k = kl3_all(p)
        ratio = np.abs(k[1:]).max() / p
        worst = max(worst, ratio)
        assert ratio <= 3 + 1e-9, (p, ratio)
    print(f"all primes p <= {n}: max |Kl3(a;p)|/p over a != 0 is {worst:.6f} (bound 3)")


if __name__ == "__main__":
    main()
