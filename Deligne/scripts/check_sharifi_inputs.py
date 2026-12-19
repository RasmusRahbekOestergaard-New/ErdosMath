"""Numerical checks of two finite-field inputs of the 182 / 168 Type II and Type III arguments,
as stated in Deligne/SharifiInputs.lean.

  (FKM)  |sum_{t != 0, -1} Kl2(A/t) Kl2(B/(t+1))| <= 8 p sqrt(p),   A, B != 0,
         Kl2(c) = sum_{u != 0} e((u + c/u)/p)       (Fouvry-Kowalski-Michel, Prop. 2)
  (Kl4)  |sum_{u,v,w != 0} e((u + v + w + c/(uvw))/p)| <= 4 p sqrt(p),   c != 0   (Deligne)

Usage: python3 check_sharifi_inputs.py [max_prime]
"""
import sys
import numpy as np


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    w_fkm = w_kl4 = 0.0
    for p in primes_upto(n):
        e = np.exp(2j * np.pi * np.arange(p) / p)
        inv = np.array([0] + [pow(y, -1, p) for y in range(1, p)])
        ys = np.arange(1, p)
        kl2 = np.array([e[(ys + c * inv[ys]) % p].sum() for c in range(p)])
        # Kl3 raw, then Kl4 raw(c) = sum_w e(w) Kl3raw(c / w).
        kl3 = np.array([(e[ys] * kl2[(c * inv[ys]) % p]).sum() for c in range(p)])
        kl4 = np.array([(e[ys] * kl3[(c * inv[ys]) % p]).sum() for c in range(p)])
        w_kl4 = max(w_kl4, np.abs(kl4[1:]).max() / (p * np.sqrt(p)))
        ts = np.array([t for t in range(1, p) if t != p - 1], dtype=np.int64)
        for A in range(1, p):
            left = kl2[(A * inv[ts]) % p]
            Bs = np.arange(1, p)[:, None]
            right = kl2[(Bs * inv[(ts + 1) % p][None, :]) % p]
            w_fkm = max(w_fkm, np.abs(right @ left).max() / (p * np.sqrt(p)))
        assert w_fkm <= 8 + 1e-9 and w_kl4 <= 4 + 1e-9, p
    print(f"p <= {n}: max ratio FKM/(p sqrt p) = {w_fkm:.4f} (bound 8), "
          f"Kl4/(p sqrt p) = {w_kl4:.4f} (bound 4)")


if __name__ == "__main__":
    main()
