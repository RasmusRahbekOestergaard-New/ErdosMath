"""Numerical checks of the Polymath8a Section 6 black boxes stated in Deligne/Polymath8aSection6.lean.

For each prime p it reports the largest |sum| / sqrt(p) over the stated parameter range.
If a hypothesis were misstated (for example a missing exceptional case), the ratio would grow
like sqrt(p); bounded ratios are evidence that the statement is right.

  (6.11)  sum_{x != 0} Kl3(x) e(bx/p),                        all b
  (6.12)  sum_{x != 0} Kl3(x) conj Kl3(ax) e(bx/p),            a != 0, (a, b) != (1, 0)
  (6.17)  sum_x K_f(x) e(hx/p),                                a != c, all h
  (6.18)  sum_x K_f(x) conj K_f(x + l) e(hx/p),                a != c, (h, l) != (0, 0)

(6.11) and (6.12) are checked for every parameter; (6.17) and (6.18) for random (a, b, c, d, e)
and every h, l. Usage: python3 check_section6.py [max_prime] [samples]
"""
import sys
import numpy as np

rng = np.random.default_rng(0)


def primes_upto(n):
    return [p for p in range(3, n + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def kl3_normalised(p):
    e = np.exp(2j * np.pi * np.arange(p) / p)
    inv = np.zeros(p, dtype=np.int64)
    for y in range(1, p):
        inv[y] = pow(y, -1, p)
    ys = np.arange(1, p)
    S = np.array([e[(ys + c * inv[ys]) % p].sum() for c in range(p)])
    k = np.array([(e[ys] * S[(a * inv[ys]) % p]).sum() for a in range(p)]) / p
    k[0] = 0  # the sums below run over x != 0
    return k, inv


def char_sums(v):
    """All sums sum_x v(x) e(bx/p), b = 0..p-1."""
    p = len(v)
    return np.fft.ifft(v) * p


def kf_vector(p, a, b, c, d, e_, inv):
    x = np.arange(p)[:, None]
    y = np.arange(p)[None, :]
    den = ((y + a * x + b) * (y + c * x + d)) % p
    ph = (inv[den] + e_ * y) % p
    vals = np.where(den == 0, 0, np.exp(2j * np.pi * ph / p))
    return -vals.sum(axis=1) / np.sqrt(p)


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 150
    samples = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    print("p    (6.11)  (6.12)  (6.17)  (6.18)   [max |sum|/sqrt(p)]")
    for p in primes_upto(n):
        k, inv = kl3_normalised(p)
        r611 = np.abs(char_sums(k)).max() / np.sqrt(p)
        r612 = 0.0
        xs = np.arange(p)
        for a in range(1, p):
            v = k * np.conj(k[(a * xs) % p])
            s = np.abs(char_sums(v))
            if a == 1:
                s[0] = 0  # excluded case a = 1, b = 0
            r612 = max(r612, s.max() / np.sqrt(p))
        r617 = r618 = 0.0
        for _ in range(samples):
            a, b, c, d, e_ = rng.integers(0, p, 5)
            if a == c:
                c = (a + 1) % p
            kv = kf_vector(p, a, b, c, d, e_, inv)
            r617 = max(r617, np.abs(char_sums(kv)).max() / np.sqrt(p))
            for l in range(p):
                s = np.abs(char_sums(kv * np.conj(np.roll(kv, -l))))
                if l == 0:
                    s[0] = 0  # excluded case h = l = 0
                r618 = max(r618, s.max() / np.sqrt(p))
        print(f"{p:<4} {r611:7.3f} {r612:7.3f} {r617:7.3f} {r618:7.3f}")


if __name__ == "__main__":
    main()
