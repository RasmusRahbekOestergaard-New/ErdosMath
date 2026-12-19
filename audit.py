# Adapted from Luka Spinoti’s audit.py for the 245 ppm candidate.
"""Reproduce the two new count tables and compare the two exponents.

Uses Python 3.11+ and the standard library. Decimal logarithms are only
for reproducing the integer literals. Lean checks all rounding inequalities.
"""

import hashlib
import re
from decimal import Decimal, ROUND_CEILING, getcontext
from fractions import Fraction as Q
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "Submission"
getcontext().prec = 180
BITS = 10**110
GRID = 10**118
THETA = Q(245, 1000000)
TAO = Q(5910643642189701387655904663837742746551,
         3249410257927940024502834842568520812309)
BASE = Q(986309958007636821540212360570578176215,
           542229570997246866534720640876570865493)


TARGET = Q(90949480617, 50000000000)

def decimal(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def read_table(name):
    text = (SRC / "Phase" / f"{name}table.lean").read_text()
    fields = {}
    for line in text.splitlines():
        for size, entries in re.findall(r"if k=(\d+) then \[([\d,]+)\]", line):
            fields.setdefault(int(size), []).append(list(map(int, entries.split(","))))
    return fields


def read_weights():
    text = (SRC / "Phase/Bills.lean").read_text()
    part = text.split("private def total")[1].split("private theorem sum")[0]
    weights = [Q(int(n), 10**99) for n in re.findall(r"(\d+) \* f", part)]
    assert len(weights) == 4
    return weights


def costs(p):
    return int((-decimal(p).ln() * BITS / Decimal(2).ln()).to_integral_value(
        rounding=ROUND_CEILING))


def encode(prob):
    """Input is a count law. The first cost is per word, the second per count."""
    k = len(prob) - 1
    nums = [round(x * GRID) for x in prob]
    nums[0] += (GRID - sum(nums)) // 2
    nums[-1] += GRID - sum(nums)
    dens = [GRID * comb(k, j) for j in range(k + 1)]
    return [nums, dens, [costs(Q(n, d)) for n, d in zip(nums, dens)],
            [costs(Q(n, GRID)) for n in nums]]


def law(table, k):
    nums, dens, _, _ = table[k]
    result = [Q(comb(k, j) * n, d) for j, (n, d) in enumerate(zip(nums, dens))]
    assert len(result) == k + 1 and sum(result) == 1 and min(result) > 0
    return result


def verify_tables():
    weights = read_weights()
    left, right = read_table("Left"), read_table("Right")
    joint = [Q(0)] * 8
    loss = 0
    for b, weight in enumerate(weights, start=1):
        k = 7 - b
        counts = [Q(comb(k, j), 2**k) * (1 + THETA * ((2*j-k)**2-k) / 2)
                  for j in range(k + 1)]
        assert left[k] == encode(counts)
        x, y = law(left, k), law(right, b)
        loss += weight * (k - sum(a*c for a, c in zip(x, left[k][2])) / BITS)
        for i, a in enumerate(x):
            for j, c in enumerate(y):
                joint[i+j] += weight * a * c
    pair = read_table("Pair")
    assert pair[7] == encode([v / sum(weights) for v in joint])
    gain = sum(weights)*7 - sum(a*c for a, c in zip(joint, pair[7][2])) / BITS
    income = (SRC / "Phase/Bills.lean").read_text().split("def income")[1]
    rates = [int(n) for n in re.findall(r"([0-9]{60,})\*n", income.split("variable")[0])]
    width, _, sites, capacity, _, _, _, _, _, _, credit = rates
    assert Q(sites, 10**99) == sum(weights)
    assert Q(width, 10**99) == sum((7-b)*w for b, w in enumerate(weights, start=1))
    assert loss < Q(width - capacity, 10**99)
    assert gain > Q(credit, 10**99)
    print(f"Row cost      {decimal(loss):.14e}")
    print(f"Joint saving  {decimal(gain):.14e}")


def verify_target():
    benchmark = (SRC / "EndStatement.lean").read_bytes()
    assert hashlib.sha256(benchmark).hexdigest() == (
        "4291e3f05781cea42f9d672ff73ceac1f6d1a0c3021038e94372fa8f7e1ad987")
    theorem = (ROOT / "Submission.lean").read_text().split("theorem Race.bound")[1]
    assert "EndStatement.ThreeSum.SolvedInTime ((90949480617 : Rat) / 50000000000)" in theorem
    final = (SRC / "Joint/Final.lean").read_text()
    num, den = re.search(r"exact ⟨_,ok,(\d+)/(\d+),", final).groups()
    rate = Q(int(num), int(den))
    assert rate < TARGET < BASE
    print(f"RAM rate      {decimal(rate):.20f}")
    print(f"New exponent  {decimal(TARGET):.40f}")
    print(f"Old exponent  {decimal(BASE):.20f}")
    print(f"Improvement   {decimal(BASE-TARGET):.14e}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions to run the audit.")
    verify_tables()
    verify_target()
