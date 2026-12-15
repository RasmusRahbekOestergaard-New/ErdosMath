# Verification tools

- `slowmax.c`: simplest exact program. Prints the largest number of equal factorials mod p.
  `gcc -O2 -o slowmax slowmax.c && ./slowmax 169916011`
- `chk.c`: checks p is prime and counts m with m! ≡ value (mod p). `./chk 169916011 140320727`
- `mlist.c`: lists those m. `./mlist 169916011 140320727`
- `verify.py`: the same checks in plain Python (no dependencies, slower).
- `heuristic.py`: the random-model estimate used to predict where a(16), a(17) should be.

The fast search program is `../search/a060427_avx512.c` (build line at its top), driven by `../search/run.sh`.
