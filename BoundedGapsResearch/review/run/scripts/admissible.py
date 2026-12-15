"""Narrow admissible k-tuples by randomised greedy sieving, plus an exact
admissibility checker.  Gives upper bounds on H(k), the minimal diameter of an
admissible k-tuple."""
import random, sys

def primes_upto(n):
    s = [True]*(n+1); s[0]=s[1]=False
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=[False]*len(s[i*i::i])
    return [i for i in range(n+1) if s[i]]

def admissible(t):
    k = len(t)
    for p in primes_upto(k):
        if len({x % p for x in t}) == p:
            return False
    return True

def greedy(k, L, rng):
    """Sieve the interval [0,L) greedily; return the narrowest k survivors."""
    S = list(range(L))
    for p in primes_upto(k):
        cnt = [0]*p
        for x in S: cnt[x % p] += 1
        m = min(cnt)
        choices = [r for r in range(p) if cnt[r] == m] if p > 2 else [rng.randrange(2)]
        # allow occasional non-minimal choices to diversify
        if rng.random() < 0.15:
            srt = sorted(range(p), key=lambda r: cnt[r])
            choices = srt[:2]
        r = rng.choice(choices)
        S = [x for x in S if x % p != r]
    if len(S) < k: return None
    best = None
    for i in range(len(S)-k+1):
        d = S[i+k-1]-S[i]
        if best is None or d < best[0]: best = (d, S[i:i+k])
    return best

def search(k, iters, rng):
    best = None
    for _ in range(iters):
        L = rng.randint(int(4*k), int(9*k))
        g = greedy(k, L, rng)
        if g and (best is None or g[0] < best[0]):
            t = [x - g[1][0] for x in g[1]]
            assert admissible(t)
            best = (g[0], t)
    return best

if __name__ == "__main__":
    rng = random.Random(1)
    lo, hi, iters = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    for k in range(lo, hi+1):
        d, t = search(k, iters, rng)
        print(k, d, t, flush=True)
