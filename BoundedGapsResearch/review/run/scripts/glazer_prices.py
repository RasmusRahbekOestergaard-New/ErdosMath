"""Re-run of the shell-price recurrence of the 158 manuscript (Glazer / GPT-6.3 Astra, commit 83f91d4,
manuscript/chapters/prices.tex section "Integer recurrence", data in chapters/data.tex Table W), in exact
integer / rational arithmetic, and the same recurrence with the Young-dependent rows S74..S81 removed.

Usage: glazer_prices.py path/to/data.tex        (the file is read as data; none of their code is run)

Without rows S74..S81 (no hybrid large sieve): an inner shell whose pair falls in one of those rows has only
the C_1 identity, so its scalar price is d_1/w_* instead of (1/c_i + w_*/d_1)^(-1); the S family's weight
K_S is cut at row 73 (suffix sums stop there).  Shares are NOT re-optimised, so this is a valid but
pessimistic variant.  Output: the checksums of the manuscript, and the change in the inner prices 1/p_r.
"""
import sys, re
from fractions import Fraction as Fr
from math import ceil, floor

ALPH = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"
VAL = {c: i for i, c in enumerate(ALPH)}


def b62(s):
    v = 0
    for ch in s:
        v = 62 * v + VAL[ch]
    return v


def read_W(path):
    fields = []
    for line in open(path):
        m = re.match(r"^W(\d{3}) (\S+) (\d{5})\s*$", line)
        if m:
            assert b62(m[2]) % 65521 == int(m[3]), "checksum " + m[1]
            fields.append((int(m[1]), m[2]))
    fields.sort()
    assert [f[0] for f in fields] == list(range(1, len(fields) + 1))
    s = "".join(f[1] for f in fields)
    pos = 0; recs = []
    while pos < len(s):
        Q = b62(s[pos:pos + 9]); pos += 9
        sh = []
        while len(sh) < 82:
            e = VAL[s[pos]]; pos += 1
            if 1 <= e <= 9:
                sh.append(b62(s[pos:pos + e])); pos += e
            else:
                assert e == 0
                r = b62(s[pos:pos + 2]); pos += 2
                sh.extend([sh[-1]] * r)
        assert len(sh) == 82
        recs.append((Q, sh))
    return recs, len(s)


A_THRESH = """400074 400406 400734 401062 401394 401722 402054 402382 402714
403042 403370 403702 404030 404362 404690 405022 405350 405691
406052 406408 406768 407124 407484 407840 408196 408556 408912
409272 409628 409989 410344 410700 411061 411417 411777 412133
412493 412849 413205 413565 413921 414281 414637 414997 415353
415709 416069 416425 416786 417142 417502 417858 418214 418574
418930 419290 419646 420006 420362 420718 421078 421434 421794
422150 422511 422867 423222 423583 423939 424299 424655 425015
425371 425727 426087 426443 426803 427159 427519 427875 428231""".split()
D18 = [550808538222859167, 625344697068963665, 803723422765155538, 1065134067272878168, 1335845685298959493, 2700172048053611395]


def run(recs, drop_from=None, reopt=False):
    """drop_from = 74 removes rows S74..S81; None is the manuscript's recurrence"""
    E0 = 10 ** 34; Rp = 10 ** 15; Rq = 10 ** 13
    delta = [Fr(0)] + [Fr(int(a) - 400000, 10 ** 6) for a in A_THRESH]
    Aq = [None] + [Fr(3300 * 625, 720) * (delta[l] ** 4 - delta[l - 1] ** 4) for l in range(1, 82)]
    Jq = [None]
    for l in range(1, 82):
        d = delta[l]
        v = (1230 - 1100 * min(d, Fr(264, 10000))) * d * d
        if d > Fr(264, 10000):
            v *= Fr(628, 617) * (Fr(1472, 10000) / (Fr(2, 10) - 2 * d)) ** 2
        Jq.append(v)
    d = [Fr(x, 10 ** 18) for x in D18]
    T = [525858] + [-(-286600 * (6379 + i) // 3477) for i in range(1, 82)] + [532888, 534040, 535192, 537470, 541220, 10 ** 6]
    kcut = [3477 * t // 286600 for t in T]
    assert kcut[:82] == [6379 + i for i in range(82)] and kcut[82:] == [6464, 6478, 6492, 6520, 6566, 12131]
    ends = list(range(3192, 3272)) + list(range(3276, 3478))
    assert len(ends) == len(recs) == 282
    I = [0] * 3190
    qhat = [0] * 3478
    top = 81 if drop_from is None else drop_from - 1
    prev = 3190
    for b, (Qi, sh) in enumerate(recs):
        jb = ends[b]
        for r in range(prev + 1, jb + 1):
            qhat[r] = Qi
        prev = jb
        Qb = Fr(Qi, Rq)
        rho = 1 / Qb - (1 / Fr(recs[b + 1][0], Rq) if b + 1 < len(recs) else 0)
        Wsum = sum(sh)
        w = [None] + [Fr(x, Wsum) for x in sh[:81]]; wstar = Fr(sh[81], Wsum)
        lcut = [max(0, min(3189, kc - jb)) for kc in kcut]
        if drop_from is not None:
            for l in range(drop_from, 82):
                w[l] = Fr(0)
            if reopt:
                # crude one-parameter re-allocation for this prefix: common share lam, S rows <= 73 rescaled to
                # 1 - lam; lam minimises the unweighted sum of the scalar prices over the charged shells <= 3182
                base = w[:]; sS = sum(base[1:drop_from])
                best = None
                for step in range(1, 60):
                    lam = Fr(step, 60)
                    if sS == 0:
                        lam = Fr(1)
                    ww = [None] + [(x * (1 - lam) / sS if sS else Fr(0)) for x in base[1:]]
                    v = [float(x / j) if x else 0.0 for x, j in zip(ww[1:], Jq[1:])]
                    tot = 0.0; c = 0.0; suf = [0.0] * 83
                    for l in range(top, 0, -1):
                        suf[l] = suf[l + 1] + v[l - 1]
                    for i in range(1, 88):
                        nsh = max(0, min(lcut[i], 3182) - lcut[i - 1])
                        if i <= top:
                            c += float(Aq[i]) / suf[i] if suf[i] > 0 else float('inf')
                            price = 1 / (1 / c + float(lam / d[0])) if c > 0 else 0.0
                        elif i <= 81:
                            price = float(d[0] / lam)
                        else:
                            price = float(d[i - 82] / lam)
                        if nsh:
                            tot += nsh * price
                    if best is None or tot < best[0]:
                        best = (tot, lam, ww)
                    if sS == 0:
                        break
                wstar = best[1]; w = best[2]
                if w[top] == 0 and sS:
                    pass
        # constraints the manuscript places on shares (comparison:squares): nonnegative, sum one (at most one is enough), w_* > 0
        assert wstar > 0 and all(x >= 0 for x in w[1:]) and sum(w[1:]) + wstar <= 1, "share constraints"
        Lp = [0] * 83
        for l in range(top, 0, -1):
            Lp[l] = Lp[l + 1] + floor(E0 * w[l] / Jq[l])
        N = [0] * 82
        Vp = [None] * 88
        dead = False                                    # v_l = 0 for some l <= i: c_i infinite, alpha_i = 0
        for i in range(1, 82):
            if i <= top and not dead and Lp[i] > 0:
                N[i] = N[i - 1] + ceil(Fr(E0 * E0) * Aq[i] / Lp[i])
                R = (E0 * E0) // N[i] + floor(E0 * wstar / d[0])
            else:
                dead = True
                R = floor(E0 * wstar / d[0])            # only the C_1 identity is used (alpha_i = 0)
            Vp[i] = -(-(E0 * E0) // R)
        for l in range(1, 7):
            Vp[81 + l] = ceil(E0 * d[l - 1] / wstar)
        for i in range(1, 88):
            if lcut[i] > lcut[i - 1]:
                add = ceil(rho * Vp[i])
                for r in range(lcut[i - 1] + 1, lcut[i] + 1):
                    I[r] += add
    phat = [0] + [(Rp * E0) // (E0 + I[r]) for r in range(1, 3190)]
    return phat, qhat, I


if __name__ == "__main__":
    recs, nd = read_W(sys.argv[1])
    print(f"Table W: {nd} digits, {len(recs)} records; first record Q={recs[0][0]}, shares {recs[0][1][:3]}...")
    p, q, I = run(recs)
    print("manuscript recurrence: min p^ =", min(p[1:]), " max q^ =", max(q), " sum p^ =", sum(p), " sum q^ =", sum(q))
    ok = (min(p[1:]) == 22903243421763 and max(q) == 4212462200511746 and sum(p) == 3103179033958398815 and sum(q) == 20868669072882575)
    print("matches the four checksums printed in the manuscript:", ok)
    h = 0.2866 / 3477
    inv = lambda pp, r: (1e15 / pp[r]) if pp[r] else float('inf')
    paid = sum(inv(p, r) - 1 for r in range(1, 3183))
    print("first charged shell in the manuscript:", min(r for r in range(1, 3190) if p[r] < 10 ** 15),
          "; unweighted sum of (1/p - 1) over shells <= 3182 (U vanishes above):", round(paid, 3))
    for name, kw in (("no rows S74..S81, shares as printed", dict(drop_from=74)),
                     ("no rows S74..S81, shares re-allocated per prefix (crude)", dict(drop_from=74, reopt=True))):
        p2, q2, I2 = run(recs, **kw)
        ch = [r for r in range(1, 3190) if p2[r] != p[r]]
        paid2 = sum(inv(p2, r) - 1 for r in range(1, 3183))
        print(f"--- {name}: {len(ch)} inner shells change ({ch[0]}..{ch[-1]}); unweighted sum of (1/p-1) over shells <= 3182: {paid2:.3f} (x{paid2/paid:.3f})")
        print("  shell  z=(r-1)h   1/p manuscript   1/p variant   (1/p-1) ratio")
        for r in (2950, 2980, 3000, 3020, 3040, 3060, 3080, 3100, 3120, 3140, 3150, 3160, 3170, 3175, 3180, 3182):
            a_, b_ = inv(p, r), inv(p2, r)
            print(f"  {r:5d}  {(r-1)*h:.5f}   {a_:12.5f}   {b_:12.5f}   {(b_-1)/(a_-1) if a_ > 1 else float('nan'):.3f}")
