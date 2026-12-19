"""Numerical check of the four-cycle Fourier bound (Song-Yue, arXiv:2612.03693, Theorem A.1),
as stated in Deligne/FourCycle.lean.

  K3(a)        = p^-1 sum_{u,v != 0} e((u + v + a/(uv))/p)
  C(A, B, c)   = sum_{h != 0} K3(Ah) conj K3(Bh) e(ch/p)
  K_ij(r1, r2) = C(alpha r2 / (m_i r1^2), alpha r1 / (n_j r2^2), 1)      (r1 r2 != 0)
  F            = K_11 conj K_21 K_22 conj K_12,   S(xi) = sum_{r1, r2} F(r1, r2) e((xi . r)/p)

Theorem A.1: S(xi) = O(p^3) + O(p^{7/2}) 1_Z(xi) with |Z| bounded when m1 != m2 and n1 != n2;
with a repeated row or column, O(p^3) + O(p^{7/2}) 1_E + O(p^4) 1_{xi = 0}.
For each prime we print, over random parameters, the largest |S|/p^3 outside the D largest
frequencies (D = 4), the largest |S|/p^3 overall, and |S(0)|/p^3 in the repeated case.
Usage: python3 check_fourcycle.py [max_prime] [samples]
"""
import sys
import numpy as np

rng = np.random.default_rng(1)


def primes_between(a, b):
    return [p for p in range(a, b + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def setup(p):
    e = np.exp(2j * np.pi * np.arange(p) / p)
    inv = np.zeros(p, dtype=np.int64)
    for y in range(1, p):
        inv[y] = pow(y, -1, p)
    ys = np.arange(1, p)
    S = np.array([e[(ys + c * inv[ys]) % p].sum() for c in range(p)])
    k3 = np.array([(e[ys] * S[(a * inv[ys]) % p]).sum() for a in range(p)]) / p
    # C(A, B, 1) for all A, B (index 0 unused).
    hs = np.arange(1, p)
    C = np.zeros((p, p), dtype=complex)
    for A in range(1, p):
        row = k3[(A * hs) % p] * e[hs]
        C[A, 1:] = np.array([(row * np.conj(k3[(B * hs) % p])).sum() for B in range(1, p)])
    return inv, C


def fourcycle_fourier(p, inv, C, al, m1, m2, n1, n2):
    r = np.arange(1, p)
    r1 = r[:, None]
    r2 = r[None, :]
    def K(m, n):
        A = (al * r2 * inv[(m * r1 * r1) % p]) % p
        B = (al * r1 * inv[(n * r2 * r2) % p]) % p
        return C[A, B]
    F = np.zeros((p, p), dtype=complex)
    F[1:, 1:] = K(m1, n1) * np.conj(K(m2, n1)) * K(m2, n2) * np.conj(K(m1, n2))
    return np.fft.ifft2(F) * p * p


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    samples = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    D = 4
    print("p    distinct: rest/p^3  max/p^3 | repeated: rest/p^3  max/p^3  S(0)/p^3")
    for p in primes_between(5, n):
        inv, C = setup(p)
        d_rest = d_max = r_rest = r_max = r_zero = 0.0
        for s in range(2 * samples):
            al, m1, n1 = rng.integers(1, p, 3)
            if s < samples:
                m2 = (m1 + rng.integers(1, p)) % p or 1
                n2 = (n1 + rng.integers(1, p)) % p or 1
                if m2 == m1 or n2 == n1:
                    continue
            else:
                m2, n2 = m1, (n1 + rng.integers(1, p)) % p or 1
            mag = np.sort(np.abs(fourcycle_fourier(p, inv, C, al, m1, m2, n1, n2)).ravel())[::-1]
            if s < samples:
                d_rest = max(d_rest, mag[D] / p ** 3); d_max = max(d_max, mag[0] / p ** 3)
            else:
                S = fourcycle_fourier(p, inv, C, al, m1, m2, n1, n2)
                r_zero = max(r_zero, abs(S[0, 0]) / p ** 3)
                a = np.abs(S); a[0, 0] = 0
                rest = np.sort(a.ravel())[::-1]
                r_rest = max(r_rest, rest[p] / p ** 3); r_max = max(r_max, rest[0] / p ** 3)
        print(f"{p:<4} {d_rest:15.3f} {d_max:8.3f} | {r_rest:15.3f} {r_max:8.3f} {r_zero:9.3f}")


if __name__ == "__main__":
    main()
