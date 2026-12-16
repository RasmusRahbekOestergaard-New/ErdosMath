#!/usr/bin/env python3
"""Replace repository links in upload_manifest.json by book citations (run after metadata.py)."""
import json, re
BOOK = "N. P. Brown and N. Ozawa, C*-Algebras and Finite-Dimensional Approximations, Graduate Studies in Mathematics 88, AMS, 2008"
LOC = {'BrownOzawa268': 'Theorem 2.6.8', 'BrownOzawa337': 'Proposition 3.3.7', 'BrownOzawa41': 'Section 4.1'}
m = json.load(open('upload_manifest.json'))
def loc(name): return LOC[re.search(r'BrownOzawa(268|337|41)', name).group(0)]
for d in m['definitions']: d['source'] = f"{BOOK}, {loc(d['definition_name'])}"
for t in m['theorems']: t['source'] = f"{BOOK}, {loc(t['theorem_name'])}"
for s in m['solutions']:
    f = re.search(r'BrownOzawa(268|337|41)', s['theorem_name']).group(0)
    s['explanation'] = re.sub(r'Transplanted unchanged from the source repository \([^)]*\)\.',
        f'Transplanted unchanged from {f}.lean by Rasmus Østergaard (written with assistance from ChatGPT).', s['explanation'])
    s['explanation'] = s['explanation'].replace('`_private.BrownOzawa337.0.BrownOzawa337.extend_fn`', '`extend_fn`')
json.dump(m, open('upload_manifest.json', 'w'), indent=1, ensure_ascii=False)
assert 'blob/SHA' not in json.dumps(m)
print('ok')
