"""Cut [1, m15 + 1) into pieces of at most 2^20 numbers, never crossing a boundary m_i + 1,
and compute each piece's product mod p. Writes chunks.json (input to gen.py)."""
import json
p = 34614961
ms = [45566, 291444, 1119644, 3438999, 3614660, 4448849, 5767103, 11242336,
      11684541, 12800791, 18784810, 19897411, 19969551, 23762668, 33505794, 34394461]
B = [1] + [m + 1 for m in ms]
L = 1 << 20
cuts = []
for lo, hi in zip(B, B[1:]):
    c = lo
    while c < hi:
        cuts.append(c); c = min(c + L, hi)
cuts.append(B[-1])
chunks = []
for a, b in zip(cuts, cuts[1:]):
    r = 1
    for x in range(a, b): r = r * x % p
    chunks.append([a, b, r])
# sanity: factorial residues
f, res = 1, {}
for a, b, r in chunks:
    f = f * r % p; res[b - 1] = f
assert all(res[m] == 33919633 for m in ms), [res[m] for m in ms]
json.dump({'p': p, 'ms': ms, 'boundaries': B[1:], 'chunks': chunks}, open('chunks.json', 'w'), indent=0)
print(len(chunks), 'chunks')
