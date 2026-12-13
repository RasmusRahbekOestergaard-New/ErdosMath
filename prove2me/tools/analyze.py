import sys, collections
from graph import load
D=load(sys.argv[1]); roots=sys.argv[2].split(',')
reach=set(); st=list(roots)
while st:
    n=st.pop()
    if n in reach: continue
    reach.add(n); st+= D[n]['T']|D[n]['V']
print(len(reach), 'of', len(D))
defs=[n for n in reach if D[n]['kind']!='theorem']
print('defs',len(defs))
for n in defs:
    th=[d for d in D[n]['T']|D[n]['V'] if D[d]['kind']=='theorem']
    if th: print('def uses thm', n, th)
allm=sorted({r['module'] for r in D.values()})
print('unreached modules', [m for m in allm if m not in {D[n]['module'] for n in reach}])
L=lambda n:D[n]['endLine']-D[n]['startLine']+1
th=[n for n in reach if D[n]['kind']=='theorem']
print(collections.Counter('big' if L(n)>40 else 'mid' if L(n)>10 else 'small' for n in th))
print('lines in reach', sum(L(n) for n in reach))
