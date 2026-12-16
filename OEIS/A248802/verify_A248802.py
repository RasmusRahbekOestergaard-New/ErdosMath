"""Independent finite proof of the divisor table for A248802(300*n+68).

Python 3, no dependencies. For fixed d the state at n is
x = 2 ** (2 ** (300*n+68)) mod d. A repeated state forces the entire
subsequent trajectory to repeat, since its successor depends only on x.
"""
def orbit(d):
    x = pow(2, 1 << 68, d)
    seen = {}
    hits = []
    while x not in seen:
        n = len(seen)
        seen[x] = n
        if (4 * x + 3) % d == 0:
            hits.append(n)
        x = pow(x, 1 << 300, d)
    return seen[x], len(seen) - seen[x], hits


def verify():
    table = {}
    for d in range(2, 2252):
        start, period, hits = orbit(d)
        if hits:
            table[d] = (start, period, hits)
    expected = {1399: (0, 29, [19]), 2251: (0, 1, [0])}
    if table != expected:
        raise ArithmeticError(table)
    print("All 2250 divisors checked. Entries show cycle start, period, hit indices.")
    print(table)
    print("Least factor: 1399 for n = 19 mod 29, otherwise 2251.")


if __name__ == "__main__":
    verify()
