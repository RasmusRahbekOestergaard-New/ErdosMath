"""Combined a(17) progress over all workers: python3 status.py [NWORKERS]
Prints the frontier F (every prime below F is done) and all hits. A prime with 18+ equal factorials
is a(17) once it is the smallest such hit and lies below the frontier."""
import glob, re, sys
START, SEG = 169916012, 500000
done = set()
for f in glob.glob("done_w*.txt"):
    for line in open(f):
        if line.strip():
            lo, hi = map(int, line.split()); done.add(lo)
k = 0
while START + k * SEG in done: k += 1
F = START + k * SEG
print(f"blocks done: {len(done)}, frontier: every prime below {F} is done ({F/1e6:.1f}M)")
hits = []
for f in glob.glob("hits_w*.txt"):
    for line in open(f):
        m = re.match(r"p=(\d+) count=(\d+) value=(\d+)", line)
        if m: hits.append(tuple(map(int, m.groups())))
for p, c, v in sorted(hits):
    flag = " <-- 18+" + (" and below frontier: this is a(17)" if p < F and c >= 18 and p == min(q for q, cc, _ in hits if cc >= 18) else "") if c >= 18 else ""
    print(f"p={p} count={c} value={v}{flag}")
