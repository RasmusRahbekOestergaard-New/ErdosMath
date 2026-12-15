#!/usr/bin/env python3
"""Replace repository links in upload_manifest.json by book citations (run after metadata.py)."""
import json, re
BOOK = "N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, AMS, 2008"
LOC = {'BrownOzawa419': 'Proposition 4.1.9'}
m = json.load(open('upload_manifest.json'))
def loc(name): return 'Proposition 4.1.9'
for d in m['definitions']: d['source'] = f"{BOOK}, {loc(d['definition_name'])}"
for t in m['theorems']: t['source'] = f"{BOOK}, {loc(t['theorem_name'])}"
for s in m['solutions']:
    f = 'BrownOzawa419'
    s['explanation'] = re.sub(r'Transplanted unchanged from the source repository \([^)]*\)\.',
        f'Transplanted unchanged from {f}.lean by Rasmus Østergaard (written with assistance from ChatGPT).', s['explanation'])
    s['explanation'] = s['explanation'].replace('`_private.BrownOzawa337.0.BrownOzawa337.extend_fn`', '`extend_fn`')
json.dump(m, open('upload_manifest.json', 'w'), indent=1, ensure_ascii=False)
assert 'blob/SHA' not in json.dumps(m)
print('ok')
