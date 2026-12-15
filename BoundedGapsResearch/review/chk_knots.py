import sys
sys.path.insert(0,'run/scripts')
from fractions import Fraction as Fr
import re
D=sys.argv[1]
def prof(tag):
    rows=[]
    for line in open(D):
        m=re.match(r"^%s(\d{3})\s+(-?\d+)\s+(-?\d+)\s+(-?\d+)\s+(-?\d+)\s+(-?\d+)\s*$"%tag,line)
        if m: rows.append([int(x) for x in m.groups()])
    rows.sort()
    return [Fr(r[1],10**15) for r in rows],[[Fr(r[2+a],10**15) for r in rows] for a in range(4)], [r[0] for r in rows]
h=Fr(2866,10000)/3477
for tag in 'FU':
    kn,v,ids=prof(tag)
    print(tag,len(kn),'first',float(kn[0]),'last',float(kn[-1]),'ids',ids[0],ids[-1], 'sorted', all(kn[i]<kn[i+1] for i in range(len(kn)-1)), 'ids consecutive', ids==list(range(ids[0],ids[0]+len(ids))))
    gaps=[kn[i+1]-kn[i] for i in range(len(kn)-1)]
    print('  min gap',float(min(gaps)),'max gap',float(max(gaps)),'2h',float(2*h))
    # max knots strictly inside any window of width 2h aligned at n h
    mx=0
    for n in range(3477):
        lo,hi=h*n,h*(n+2)
        c=sum(1 for t in kn if lo<t<hi)
        mx=max(mx,c)
    print('  max knots strictly inside a [nh,(n+2)h] window:',mx)
    print('  first vals',[float(x[0]) for x in v],'last vals',[float(x[-1]) for x in v])
    print('  max abs val',float(max(abs(x) for r in v for x in r)), 'max slope', float(max(abs((r[j+1]-r[j])/(kn[j+1]-kn[j])) for r in v for j in range(len(kn)-1))))
