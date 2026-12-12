"""Collect runs/*.opt.json into a per-size summary table (markdown on stdout)."""
import glob, json, collections

recs = []
for p in sorted(glob.glob('runs/*.opt.json')):
    recs += json.load(open(p))
named = {l.split()[0]: l.split()[1] for l in open('templates/vega_named.txt')}
by_n = collections.defaultdict(list)
for r in recs:
    by_n[r['n']].append(r)
print('| vertices | templates | max 50·f found | templates reaching 1 (C₅/Petersen face) | best value off the face | any > 1? |')
print('|---:|---:|---:|---:|---:|---|')
for n in sorted(by_n):
    rs = by_n[n]
    best = max(r['ratio_to_1_50'] for r in rs)
    at1 = sum(abs(r['ratio_to_1_50'] - 1) < 1e-7 for r in rs)
    off = [r['ratio_to_1_50'] for r in rs if abs(r['ratio_to_1_50'] - 1) >= 1e-7]
    print(f"| {n} | {len(rs)} | {best:.8f} | {at1} | {max(off):.6f} | {'YES' if any(r['exceeds'] for r in rs) else 'no'} |"
          if off else
          f"| {n} | {len(rs)} | {best:.8f} | {at1} | – | {'YES' if any(r['exceeds'] for r in rs) else 'no'} |")
print()
for r in recs:
    if r['g6'] in named:
        print(f"- {named[r['g6']]} ({r['n']} vertices, {r['faces']} induced C₅/Petersen faces): max 50·f found = {r['ratio_to_1_50']:.8f}")
print()
print('Exceeding 1/50:', [r['g6'] for r in recs if r['exceeds']] or 'none')
