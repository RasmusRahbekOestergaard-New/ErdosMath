# Sanity checks of the reformulations in notes.md on the known examples (which use 1).
from fractions import Fraction as F
from math import prod
def S(A): return sum(F(1, a) for a in A)
def num(A): return prod(A) * S(A)
examples = [([1, 5], [2, 3]), ([1, 41], [2, 3, 7]), ([1, 1805], [2, 3, 7, 43]),
            ([1, 3, 11, 331], [2, 5, 1559])]
for P, Q in examples:
    assert S(P) * S(Q) == 1
    X, Y = prod(P), prod(Q)
    # structure theorem: num P = prod Q, num Q = prod P
    assert num(P) == Y and num(Q) == X
    # square test: num(P u Q) +- 2 prod = (Y +- X)^2
    N, M = num(P + Q), X * Y
    assert N + 2 * M == (X + Y) ** 2 and N - 2 * M == (X - Y) ** 2
    # remove-one-element form: for every r in Q, with Q' = Q - {r}:
    #   S(P) S(Q') + prod Q'/prod P = 1   and   r = num P / prod Q'
    for r in Q:
        Qp = [q for q in Q if q != r]
        assert S(P) * S(Qp) + F(prod(Qp), X) == 1 and num(P) / prod(Qp) == r
    print("ok", P, Q)

# Two-element completion: with D = X0*Y0 - a*b, (D p - b X0)(D q - a Y0) = (X0 Y0)^2.
for P, Q in examples:
    for p in P:
        for q in Q:
            P0 = [x for x in P if x != p]; Q0 = [x for x in Q if x != q]
            X0, Y0 = prod(P0), prod(Q0); a, b = num(P0), num(Q0)
            D = X0 * Y0 - a * b
            assert (D * p - b * X0) * (D * q - a * Y0) == (X0 * Y0) ** 2
            # the structure theorem forces the factors: D p = b X0 + Y0^2, D q = a Y0 + X0^2
            assert D * p == b * X0 + Y0 ** 2 and D * q == a * Y0 + X0 ** 2
# |Q| = 2 form: Q = {q, X - q}, A = q - q^2/X
P, Q = [1, 5], [2, 3]
assert S(P) == 2 - F(4, prod(P)) and sorted(Q) == [2, prod(P) - 2]
print("two-element completion and |Q|=2 identities ok")
