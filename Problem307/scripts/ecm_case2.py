# Stage 2 for the Case-2 bases that survive kill_case2.py: partial factorisation of
# alpha = N' + 2M' and beta = N' - 2M' by ECM (python-flint factor_smooth), then
#  * killed:     some prime factor l has (M'/l) = -1, or an unfactored cofactor has Jacobi -1;
#  * factored:   alpha or beta is completely factored (remaining cofactor 1 or a proven prime),
#                with every Legendre symbol +1;  the factorisation is saved for the
#                square-root enumeration (roots_case2.py);
#  * open:       neither.
import sys, json, gmpy2
from gmpy2 import mpz
from flint import fmpz
from multiprocessing import Pool
# usage: ecm_case2.py INPUT_SETS BITS OUTPUT_PREFIX
INP, BITS, OUT = sys.argv[1], int(sys.argv[2]), sys.argv[3]
def classify(line):
    R = list(map(int, line.split()))
    M = mpz(1)
    for p in R: M *= p
    N = sum(M // p for p in R)
    info = {"R": R}
    full = {}
    for name, c in (("alpha", N + 2 * M), ("beta", N - 2 * M)):
        fac = fmpz(int(c)).factor_smooth(BITS)
        primes = []; cof = 1
        for p, e in fac:
            p = int(p)
            if p == 2:
                # 2-adic condition: M' must be a square mod 2^min(e,3)
                if all((x * x - M) % (1 << min(e, 3)) for x in range(1 << min(e, 3))):
                    return ("killed", R, name, 2)
                primes.append((2, e)); continue
            if fmpz(p).is_prime():
                if gmpy2.jacobi(M, p) == -1: return ("killed", R, name, p)
                primes.append((p, e))
            else:
                if gmpy2.jacobi(M, p) == -1: return ("killed", R, name, "cofactor")
                cof *= p ** e
        if cof == 1: full[name] = primes
    if full: return ("factored", R, full)
    return ("open", R)
if __name__ == "__main__":
    lines = open(INP).read().split("\n"); lines = [l for l in lines if l.strip()]
    with Pool(4) as pool: res = pool.map(classify, lines, chunksize=8)
    from collections import Counter
    print(Counter(r[0] for r in res))
    with open(OUT + ".json", "w") as f: json.dump(res, f)
    with open(OUT + "_open.txt", "w") as f:
        for r in res:
            if r[0] == "open": f.write(" ".join(map(str, r[1])) + "\n")
