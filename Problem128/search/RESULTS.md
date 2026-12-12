# Template search results

`template_opt.py` maximises f_H over the weight simplex for each template. It uses a local
ascent: a trust-region LP on the pieces that are nearly active. Two kinds of starts were used:
random starts, and *face starts* near the balanced weighting of every induced C₅ and Petersen
subgraph. Without face starts, random starts miss the value 1/50, which only shows up on
those faces. The output is numerical evidence, not a proof.

Runs (outputs in `results/`):

* `le13_*`: every TF-MTF template on at most 13 vertices, plus the Grötzsch graph and
  Vega2_1/Vega2_0. 10 random starts, and 6 face starts on **every** induced C₅/Petersen face.
* `cap_*`: all 91 TF-MTF templates on 14 vertices plus the Vega graphs Vega3_0–Vega3_3
  (14–16 vertices). 10 random starts, and 2 face starts on each of at most 10 faces per template.
  For these runs the field `faces` in the JSON is the capped count (10), not the total.

The Vega graphs are listed again in their own (non-canonical) graph6 form, so the template
counts below have one or two duplicates per size compared with the TF-MTF counts in the
README.

| vertices | templates | max 50·f found | templates reaching 1 (C₅/Petersen face) | best value off the face | any > 1? |
|---:|---:|---:|---:|---:|---|
| 2 | 1 | 0.00000000 | 0 | 0.000000 | no |
| 5 | 1 | 1.00000000 | 1 | – | no |
| 8 | 1 | 1.00000000 | 1 | – | no |
| 9 | 1 | 1.00000000 | 1 | – | no |
| 10 | 2 | 1.00000000 | 2 | – | no |
| 11 | 5 | 1.00000000 | 5 | – | no |
| 12 | 9 | 1.00000000 | 9 | – | no |
| 13 | 25 | 1.00000000 | 25 | – | no |
| 14 | 92 | 1.00000000 | 92 | – | no |
| 15 | 2 | 1.00000000 | 2 | – | no |
| 16 | 1 | 1.00000000 | 1 | – | no |

Named templates: Grötzsch (11 vertices), Vega2_1 (12), Vega2_0 (13), Vega3_3 (14), Vega3_1 and
Vega3_2 (15), and Vega3_0 (16). For every one of them the maximum found is exactly
50·f = 1.00000000.

**No template exceeds 1/50.** For every template the best value found is exactly 1/50, attained
at a balanced C₅ (or Petersen) face. Every random start ended strictly below 1/50.

So, numerically, the conjecture holds for every graph whose twin quotient has at most 14
vertices, and for blow-ups of the Vega graphs Vega3_0–Vega3_3. For the Grötzsch graph, part of
this is proved exactly: see `../proof/README.md`.

Reproduce:

```bash
gcc -O2 -o mtf_filter mtf_filter.c
python3 template_opt.py templates/all_le13.g6 10 6 1000    # le13 runs (split into 4 parts in practice)
python3 template_opt.py templates/mtf14.g6 10 2 10          # cap runs
python3 summarize.py
```
