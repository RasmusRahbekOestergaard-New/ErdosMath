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
NUMS = {6: [156767151232791478162736904868763100648966828856661445768739651037280131973951402519433876915434474757665793435415586, 938528283514956680199848642653616186122154371638925220361394682712379326768223422907773807898686436729167587336385904, 2343232850305858408409057448657910679560207053501346397635050090448912752680151499587541930492467188724030148079119843, 3122943429892786866456714007639420067337343492006133872469631151602855577155347349970500769386823799578272942298157334, 2343232850305858408409057448657910679560207053501346397635050090448912752680151499587541930492467188724030148079119843, 938528283514956680199848642653616186122154371638925220361394682712379326768223422907773807898686436729167587336385904, 156767151232791478162736904868763100648966828856661445768739651037280131973951402519433876915434474757665793435415586], 5: [313188384772581890080168490517217169624745152343398596709398549084644925711280235711250169428743096192096003229250226, 1563184375797163784030770220747617974833049912795998866519141237432950721434520565979665287538320847461036658298979057, 3123627239430254325889061288735164855542204934860602536771460213482404352854199198309084543032936056346867338471770717, 3123627239430254325889061288735164855542204934860602536771460213482404352854199198309084543032936056346867338471770717, 1563184375797163784030770220747617974833049912795998866519141237432950721434520565979665287538320847461036658298979057, 313188384772581890080168490517217169624745152343398596709398549084644925711280235711250169428743096192096003229250226], 4: [625825087837185222519184884011763546180286281124702324462300380317632363269326795204169106903500766581464218429463956, 2499998397667448770725320034621323193620597606800028651660084625413998680924618317200669606032839123555451463115921298, 3748353028990732013510990162733826520398232224150538047755229988536737911612109775190322574127320219726168636909229492, 2499998397667448770725320034621323193620597606800028651660084625413998680924618317200669606032839123555451463115921298, 625825087837185222519184884011763546180286281124702324462300380317632363269326795204169106903500766581464218429463956], 3: [1250824517573661006091483958235137024846066487551361151000847115795201879229811264436858795617385508607737389736718133, 3749175482426338993908516041764862975153933512448638848999152884204798120770188735563141204382614491392262610263281867, 3749175482426338993908516041764862975153933512448638848999152884204798120770188735563141204382614491392262610263281867, 1250824517573661006091483958235137024846066487551361151000847115795201879229811264436858795617385508607737389736718133]}
BASE = Q(7664170733726644347023833224375176731134, 4213421949238103282808948853233199893911)
TARGET = Q(5726955390640006145986048697141582583517,
           3148426670490754304737137110053917138137)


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
        counts = [Q(z, GRID) for z in NUMS[k]]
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
    assert "EndStatement.ThreeSum.SolvedInTime ((5726955390640006145986048697141582583517 : Rat) / 3148426670490754304737137110053917138137)" in theorem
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
