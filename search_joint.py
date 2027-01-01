"""Exploratory search with SciPy. Run check_joint.py for exact rational checks."""
from math import acos, cos, sqrt
from scipy.optimize import minimize

def costs(x):
    nu, xi, angle, k, shift, target = x
    a, b = .181477031, .624013709743/2
    u = 1.247186875806-a-b
    v, w = u+a, 1.678134114972+shift-a
    p = v*cos(angle)
    q = w*cos(acos((v*v+w*w-u*u)/(2*v*w))-angle)
    s = xi*a
    A = u+b-nu*a
    B = sqrt(v*v-2*p*s+s*s)+b-nu*a
    C = sqrt(w*w-2*q*s+s*s)
    matrix = a*(1+xi+((1+xi)*nu-xi)**2/(4*xi*nu))
    def pair(x,y,h):
        return sqrt((x*x+y*y-h*x*y)/(1-h*h/4))
    bounds = [matrix+.129639958132+pair(x,y,h)
              for x,y,h in [(C,A,k),(C,B,k),(A,B,2-k*k)]]
    return [target-z for z in bounds]+[target-1.815400000243+shift,
          p-.5-s,q-.5-s, B-A,C-B,2*B*B-C*C,nu*(1+xi)-xi]

for upper in (1,1.8):
    results=[]
    for nu,xi,t in [(.567,1,.3347),(.56,.98,.36),(.59,1.09,.375),(.6,1.12,.39)]:
        result=minimize(lambda x:x[-1],[nu,min(upper,xi),t,1.359254,.00036,1.816],
            method='SLSQP',bounds=[(.51,.8),(.81,upper),(.12,.48),(1.32,1.41),(0,.005),(1.8,1.85)],
            constraints={'type':'ineq','fun':costs},tol=1e-12)
        if result.success and min(costs(result.x))>=-1e-10:
            results.append(result)
    if results:
        best=min(results,key=lambda r:r.fun)
        print('xi upper bound',upper,'successful starts',len(results))
        print('nu, xi, angle, k, cutoff shift, exponent',list(map(float,best.x)))
