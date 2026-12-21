from searchbean import *
from pathlib import Path
import re
from tilt import optimize
table=optimize(.362)
dt=-3337000
dims,bb,tm,ch,O=s.schedule(dt)
assert checksz(sz,dims)=='+'*12
d=s.D
N=tm*d['k']+1
R=Q(8*N+2,d['denom'])
a1,b1,c1,d1=1,1,2,1
while a1+c1<10**40:
 m1=R.numerator*b1-a1*R.denominator
 n1=c1*R.denominator-R.numerator*d1
 if m1>n1:
  t=min((m1-1)//n1,(10**40-1-a1)//c1);a1+=t*c1;b1+=t*d1
 else:
  t=min((n1-1)//m1,(10**40-1-c1)//a1);c1+=t*a1;d1+=t*b1
assert Q(a1,b1)<R<Q(c1,d1)<s.TARGET and c1*b1-a1*d1==1
print(c1,d1,s.decimal(Q(c1,d1)).quantize(s.Decimal('1e-30')))
oldE=int(re.search(r'splitCheck17 .*?≤ (\d+)',s.P)[1])
q0=int(re.search(r'119844\d{87}',Path('Submission/Paint/Price.lean').read_text())[0])
delta=(s.cr-s.credit)
A=d['meter']
repl={**dict(zip(s.base,dims)),s.capacity:s.cap,s.credit:s.cr,s.rates[8]:s.rates[8]-delta*s.BITS,oldE:oldE-s.dE,q0:q0+O-d['z160682'],8*A+1:8*N+1,8*A+2:8*N+2}
for name,num in dict(time=tm,charge=ch,tint=s.tintNew,b=bb,meter=N,trial=N-d['position'],z160682=O,upperNum=c1,upperDen=d1,lowerNum=a1,lowerDen=b1).items():repl[d[name]]=num
def tables(st,pair):
 cnt={}
 def sub(mat):
  k=int(mat[1]);i=cnt.get(k,0);cnt[k]=i+1
  vals=[v/sum(s.weights) for v in s.joint] if pair else table[k]
  return f'if k={k} then ['+','.join(map(str,s.encode(vals)[i]))+']'
 return re.sub(r'if k=(\d+) then \[([\d,]+)\]',sub,st)
for f in [Path('CheckNumbers.lean'),Path('VerifyTarget.lean'),Path('Submission.lean'),Path('audit.py'),*[Path('Submission/'+x+'.lean') for x in 'Phase/Bills Phase/Lefttable Phase/Pairtable Paint/Parameters Paint/Price Shell/Gate Curve/Rank Curve/Aim Curve/Places Chord/LocalPrice Joint/Rounding Joint/FinalParams Joint/FinalSchedule Joint/Final'.split()]]:
 st=f.read_text()
 txt=re.sub(r'\d{30,}',lambda m:str(repl.get(int(m[0]),m[0])),st)
 if f.name in ['Lefttable.lean','Pairtable.lean']:txt=tables(st,f.name.startswith('Pair'))
 if f.name=='audit.py':txt=txt.replace('Q(31, 125000)','Q(22000, 100000000)').replace(str(s.BASE.numerator),"2265767941085283412784413541768793785309").replace(str(s.BASE.denominator),"1245618959505523702444188514920391786769")
 if f.name=='audit.py':
  txt=txt[:txt.index('THETA =')]+ 'NUMS = '+repr({n:[int(q*s.GRID) for q in probs] for n,probs in table.items()})+'\n'+txt[txt.index('BASE ='):]
  txt=txt[:txt.index('        counts =')]+'        counts = [Q(z, GRID) for z in NUMS[k]]\n'+txt[txt.index('        assert left'):]
 if f.name=='Submission.lean':txt=txt.replace('1.8189896099025534','1.8189896065655534').replace(str(s.BASE.numerator),"2265767941085283412784413541768793785309").replace(str(s.BASE.denominator),"1245618959505523702444188514920391786769")
 assert txt!=st,f
 if f.suffix=='.lean':txt='/- Modified for the row-specific search. See SEARCH.md. -/\n'+txt
 (Path('duo')/f).write_text(txt)

f=Path('duo/Submission/Chord/LocalPrice.lean')
st=f.read_text().replace('91000000,111000000,10000000,16600000','91320000,130460000,10250000,14660000')
for oldray,newray in zip(rays[::2],conesizes(sz)[::2]):
 st=st.replace(','.join(map(str,oldray[0])),','.join(map(str,newray[0])))
offsets=[d*p//100 for d,p in zip([10000000,25000000,10000000,5000000,3750000,3750000],sz)]
for i in range(6):
 st=re.sub(r'⟨[0-9]+,[0-9]+,(?=by decide,.*cert'+str(i)+'0,cert)',f'⟨{offsets[i]},{offsets[(i+1)%6]},',st)
f.write_text(st)
with Path('duo/Submission.lean').open('a') as f:
 f.write(f"""
theorem Race.below60657 :
    ({c1} : Rat) / {d1} <
    (181898960657 : Rat) / 100000000000 := by
  decide +kernel

#print axioms Race.below60657
""")
with Path('duo/VerifyTarget.lean').open('a') as f:
 f.write(f"""
example : ({c1} : Rat) / {d1} <
    (181898960657 : Rat) / 100000000000 := Race.below60657

example : (1818989606565553403 : Rat) / 1000000000000000000 <
    ({c1} : Rat) / {d1} := by
  decide +kernel

example : ({c1} : Rat) / {d1} <
    (1818989606565553404 : Rat) / 1000000000000000000 := by
  decide +kernel

#check Race.improves
#print axioms Race.improves
#print axioms Race.below60657
""")
