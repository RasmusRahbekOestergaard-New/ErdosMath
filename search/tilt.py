from beanCells import *
def optimize(t):
 s.prepare(220)
 for _ in range(5):
  table={}
  B=s.encode([q/sum(s.weights) for q in s.joint])[2]
  for i in range(1,5):
   n=7-i
   v=[s.decimal(sum(y*(B[j+h]-B[0]) for h,y in enumerate(s.law(s.Y,i)))/s.BITS) for j in range(n+1)]
   a=[s.comb(n,j)*(-s.Decimal(str(t))*d).exp() for j,d in enumerate(v)]
   nums=[round(z*s.GRID/sum(a)) for z in a]
   if n%2==0:nums[n//2]+=s.GRID-sum(nums)
   nums[0]+=(s.GRID-sum(nums))//2;nums[-1]+=s.GRID-sum(nums)
   assert nums==nums[::-1]
   table[n]=[Q(z,s.GRID) for z in nums]
  s.prepare(table)
 return table
if __name__=='__main__':
 for t in [0.361,0.3615,0.3617,0.3618,0.3619,0.362,0.3621,0.3622,0.3625,0.363]:
  tab=optimize(t)
  print(t,float(s.cost),float(s.gain),s.search(corner(Q(10152,10000),Q(1466,10000))))
