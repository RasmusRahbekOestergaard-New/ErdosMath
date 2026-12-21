"""Finite parameter comparison at the upper endpoint of each diagonal."""
from tilt import *
import csv
with open('EndpointScan.csv','w') as stream:
 writer=csv.writer(stream)
 writer.writerow(['law','parameter','old_endpoint_delta','new_endpoint_delta'])
 for name,points in [('ppm',range(21700,22301)),('exponential',range(36170,36231))]:
  for n in points:
   if name=='ppm':s.prepare(Q(n,100))
   else:optimize(str(n/100000))
   writer.writerow([name,n/(100 if name=='ppm' else 100000),*(s.search(corner(Q(x,10000),Q(1466,10000))) for x in [10152,10172])])
