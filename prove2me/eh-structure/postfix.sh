#!/bin/bash
# Restore the two local notations of PrimeGapsBridge that the generator drops.
f=staged/Definitions/Def_EH_PrimeGapsBridge.lean
grep -q 'local notation' $f || python3 - $f <<'P'
import sys;p=sys.argv[1];s=open(p).read()
a='  ⌊x⌋₊.primeCounting\n'
s=s.replace(a,a+'\nlocal notation "π(" x "; " q ", " a ")" => Real.primeCountingZMod x q a\nlocal notation "π(" x ")" => pi x\n',1)
open(p,'w').write(s)
P
