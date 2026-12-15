"""cert_mask with a lower explicit frequency cut FM (more of the sum goes through the integral-test tail and the
per-frequency omission bound).  The resulting upper bounds must stay valid, i.e. >= the true values; they should
differ from the committed ones only by the (tiny) tail allowances."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'run', 'scripts'))
import cert_mask as M
M.FM = int(sys.argv[1])
sys.argv = ['cert_mask.py'] + sys.argv[2:]
M.main()
