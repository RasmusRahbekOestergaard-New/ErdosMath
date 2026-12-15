"""Cross-check the executable against a direct scan and known large primes."""
import os, math, sys, subprocess
from array import array

exe = sys.argv[1] if len(sys.argv)>1 else './a060427'
env = dict(os.environ, OMP_NUM_THREADS='2')
def check(lo,hi,t,records):
    proc = subprocess.run([exe,str(lo),str(hi),str(t)],text=True,capture_output=True,env=env,check=True)
    expected = sorted(f'p={p} count={c} value={v}' for p,c,v in records if c>=t)
    got = sorted(proc.stdout.splitlines())
    if got != expected or f'primes={len(records)} ' not in proc.stderr:
        raise RuntimeError((lo,hi,t,proc.stderr,list(set(expected)^set(got))[:5]))

def brute(p):
    f = 1
    counts = array('I',[0])*p
    for i in range(1,p):
        f = f*i%p
        counts[f] += 1
        if i==(p-1)//2: mid = f
    c = max(counts)
    return (p,c,counts.index(c)), counts.count(c)>1, p>2 and counts[mid]==c

n = ties = mids = 0
for lo,hi in [(0,10001),(32740,32830),(65500,65600),(131000,131200),(1000000,1000080),(20,23)]:
    records = []
    for p in range(max(2,lo),hi):
        if any(p%d==0 for d in range(2,math.isqrt(p)+1)): continue
        row,tie,mid = brute(p)
        records.append(row)
        n+=1
        ties+=tie and p>320
        mids+=mid and p>320
    for t in (1,4,7,10,13,16,18,19):
        check(lo,hi,t,records)
print(exe,n,'primes vs Python full scans at 8 thresholds, including',ties,'ties and',mids,'midpoint winners above 320')
for p,c,v in [(10428007,15,8978998),(34614961,16,33919633),(169916011,17,140320727)]:
    for t in (c,c+1):check(p,p+1,t,[(p,c,v)])
print(exe,'passed positive and negative thresholds at the three record primes')
if '--large' in sys.argv:
    check(1073741789,1<<30,1,[(1073741789,12,1048946788)])
    print(exe,'passed the last prime below 2^30')
