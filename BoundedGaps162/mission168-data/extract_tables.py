import re, sys, json
txt = open(sys.argv[1]).read().splitlines()
start = next(i for i,l in enumerate(txt) if 'Table 41' in l)  # previous table caption as anchor
caps = [(i,l) for i,l in enumerate(txt) if re.search(r'Table (4[2-9]|5[0-9]): Radial integers', l)]
data = {}
prev = start
for i, cap in caps:
    m = re.search(r'Table (\d+): Radial integers vlru for grade l = (\d) and products (\d+) ≤ r ≤ (\d+)', cap)
    t, l, r0, r1 = map(int, m.groups())
    hdr = max(j for j in range(prev+1, i) if re.match(r'^\s*r\s+u\b', txt[j]))
    for line in txt[hdr+1:i]:
        s = line.replace('−', '-').split()
        if len(s) >= 3 and all(re.fullmatch(r'-?\d+', x) for x in s):
            r, u, vals = int(s[0]), int(s[1]), [int(x) for x in s[2:]]
            if r0 <= r <= r1:
                for k, v in enumerate(vals):
                    key = f"{l},{r},{u+k}"
                    assert key not in data, key
                    data[key] = v
    prev = i
    print(t, l, r0, r1)
counts = {}
for k in data:
    l, r, u = map(int, k.split(','))
    counts[(l, r)] = counts.get((l, r), 0) + 1
bad = {k: v for k, v in counts.items() if v != 31}
print(len(data), len(counts), 'bad:', bad)
json.dump(data, open(sys.argv[2], 'w'), indent=0)
