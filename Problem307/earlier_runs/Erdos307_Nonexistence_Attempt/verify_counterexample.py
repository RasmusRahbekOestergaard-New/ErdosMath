#!/usr/bin/env python3
"""Independent exact check of the known failure of two-step contraction.

No factorization or primality claim about the large cofactor is needed.
This is not a solution to Erdos 307: the return equality is not satisfied.
"""
import json
from math import isqrt, prod
from pathlib import Path


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


factors = [p for p in range(7, 374) if prime(p) and p not in {307, 317, 359}]
assert len(factors) == len(set(factors)) == 68
a = prod(factors)
da = sum(a // p for p in factors)
assert da % 30 == 0
c = da // 30
assert c > 0 and a < da and a < 31 * c

# Since D is nonnegative and obeys the product rule,
# D(D(a)) = D(30*c) = 31*c + 30*D(c) >= 31*c > a.
record = {
    'factors': factors,
    'factor_count': len(factors),
    'A': str(a),
    'D_A': str(da),
    'cofactor_C': str(c),
    'D_A_equals_30_times_C': True,
    'D_A_greater_than_A': True,
    'lower_bound_for_D_D_A': str(31 * c),
    'lower_bound_greater_than_A': True,
    'proof_rule': 'D(30*C) = 31*C + 30*D(C) >= 31*C',
    'large_cofactor_primality_used': False,
    'source_for_known_witness': 'https://github.com/ElVec1o/erdos307',
    'scope': 'Refutes universal two-step contraction only; not a solution to Erdos 307.',
}
output = Path(__file__).with_name('counterexample_data.json')
output.write_text(json.dumps(record, indent=2) + '\n')
print('Verified 68 distinct primes and all exact growth inequalities.')
print('No large-cofactor primality claim was needed.')
print('Written:', output.name)
