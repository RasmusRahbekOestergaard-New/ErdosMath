"""cert_pfu with a different discretisation (final Gauss order, explicit-frequency cut, cell chunking).
A correct certificate must give enclosures of the four finite sums that overlap the committed ones and a
lower bound that is valid (it may be weaker)."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'run', 'scripts'))
import cert_pfu as C
C.NG4 = int(sys.argv[1]); C.N1 = int(sys.argv[2])
sys.argv = ['cert_pfu.py'] + sys.argv[3:]
C.main()
