# Case-2 bases where alpha (or beta) is completely factored and every Legendre symbol is +1
# (output "factored" of ecm_case2.py).  Say c = alpha (beta is symmetric).  A solution needs
#     u^2 = r*c + M'   and   v^2 = r*d + M'      (d = the other one of alpha, beta).
# So u^2 == M' (mod c): u mod c is one of the 2^omega(c) square roots of M' mod c (c is odd and
# coprime to M').  Every r with 0 < r < K^2*c - 1 has u < K*c, so u = u0 + k*c with u0 a root
# and 0 <= k < K.  We enumerate these, and test whether r*d + M' is a square.
# Result: no solution with r < K^2 * c - 1 for this base.
#
# r is bounded.  Name the sides so that r is in Q, Q' = Q - {r}; then r = num P / prod Q'
# = A * prod P / prod Q' = A * M' / (prod Q')^2 <= A * M' < Sigma' * M', with A = sum_P 1/p and
# Sigma' = sum_R 1/p (notes.md, section 4).  So choosing K with K^2 * c - 1 >= Sigma' * M'
# covers every r, and the base is closed completely.  K is chosen per base (at least K_MIN).
import sys, json
from math import isqrt, prod
from itertools import product
from sympy.ntheory.residue_ntheory import sqrt_mod
from sympy.ntheory.modular import crt
INP, K_MIN = sys.argv[1], int(sys.argv[2])
res = json.load(open(INP))
done = 0; minbound = None; hits = 0
for item in res:
    if item[0] != "factored": continue
    R, full = item[1], item[2]
    M = prod(R); N = sum(M // p for p in R)
    alpha, beta = N + 2 * M, N - 2 * M
    name = "alpha" if "alpha" in full else "beta"
    c, d = (alpha, beta) if name == "alpha" else (beta, alpha)
    fac = full[name]
    assert prod(p ** e for p, e in fac) == c and c % 2 == 1
    mods, rootsets = [], []
    for p, e in fac:
        q = p ** e
        rs = sqrt_mod(M % q, q, all_roots=True)
        assert rs and all((x * x - M) % q == 0 for x in rs)
        mods.append(q); rootsets.append(rs)
    roots = [int(crt(mods, combo)[0]) for combo in product(*rootsets)]
    # smallest K with K^2 c - 1 >= Sigma' M' = N' (since Sigma' = N'/M'), at least K_MIN
    K = max(K_MIN, isqrt((N + 1) // c) + 2)
    assert K * K * c - 1 >= N
    assert all((u * u - M) % c == 0 for u in roots) and len(set(roots)) == 2 ** len(fac)
    for u0 in roots:
        for k in range(K):
            u = u0 + k * c
            r = (u * u - M) // c
            if r <= R[-1]: continue
            t = r * d + M
            if t >= 0 and isqrt(t) ** 2 == t:
                hits += 1; print("HIT", r, R)
    minbound = K if minbound is None else max(minbound, K)
    done += 1
print(f"{done} fully-factored bases closed for every r (r < Sigma' M' <= K^2 c - 1); "
      f"largest K needed = {minbound}; hits: {hits}")
