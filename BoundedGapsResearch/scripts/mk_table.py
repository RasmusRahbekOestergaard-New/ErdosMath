import sys
from maynard_mk import best_ratio
import mpmath as mp
d = int(sys.argv[1]); ks = [int(x) for x in sys.argv[2].split(',')]
for k in ks:
    print(k, d, mp.nstr(best_ratio(k, d), 10), flush=True)
