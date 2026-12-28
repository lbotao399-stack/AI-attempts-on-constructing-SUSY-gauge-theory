#!/usr/bin/env python3
"""Independent finite audit for frequency scope; no physical integral."""
from fractions import Fraction as F
from itertools import combinations,product
from math import comb
import json
# Gaussian integer pairs, separate implementation: all operations exact.
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def mul(x,y):return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def conj(x):return (x[0],-x[1])
def neg(x):return (-x[0],-x[1])
def mm(a,b):
 return [[sumg(mul(a[i][k],b[k][j]) for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]
def sumg(xs):
 r=(0,0)
 for x in xs:r=add(r,x)
 return r
def dag(a):return [[conj(a[j][i]) for j in range(len(a))] for i in range(len(a[0]))]
def tr(a):return sumg(a[i][i] for i in range(len(a)))
def eye(n):return [[(int(i==j),0) for j in range(n)] for i in range(n)]
z=(0,0);one=(1,0);ii=(0,1)
p=[[[z,one],[one,z]],[[z,neg(ii)],[ii,z]],[[one,z],[z,neg(one)]]]
g0=[[z for j in range(4)] for i in range(4)]
for i in range(4):g0[i][i]=(1 if i<2 else -1,0)
g=[g0]
for s in p:
 g.append([[mul(ii,s[i%2][j%2]) if i<2<=j else neg(mul(ii,s[i%2][j%2])) if j<2<=i else z for j in range(4)] for i in range(4)])
for i,j in product(range(4),repeat=2):
 a,b=mm(g[i],g[j]),mm(g[j],g[i])
 assert [[add(a[r][c],b[r][c]) for c in range(4)] for r in range(4)]==[[(2*int(i==j)*int(r==c),0) for c in range(4)] for r in range(4)]
planes=[mm(g[i],g[j]) for i,j in combinations(range(4),2)]
for i,j in product(range(6),repeat=2):assert tr(mm(dag(planes[i]),planes[j]))==(4*int(i==j),0)
eps=[[z,one],[neg(one),z]]
C=[[eps[i%2][j%2] if (i<2)!=(j<2) else z for j in range(4)] for i in range(4)]
assert mm(dag(C),C)==eye(4)
assert mm(dag(mm(C,g[0])),mm(C,g[0]))==eye(4)
chi2=F(4*6*4);T2=F(4*3*4);Sder2=2*F(1,4)*chi2;Tder2=2*F(1,4)*T2
assert (chi2,Sder2,Tder2,chi2)==(96,48,24,96)
assert chi2*chi2==96**2 and Sder2*chi2==2*48**2 and Tder2*chi2==48**2
assert 4*(Sder2*chi2)*(Tder2*chi2)==2*4608**2
assert 4*(chi2*chi2)*(Tder2*chi2)==9216**2
# Exact bookkeeping of exponential rates in units of mu.
rk=F(-1,3);re=3*rk;num=max(rk+re,2*re);den=2*rk
assert (re,num,den,num-den)==(-1,F(-4,3),F(-2,3),F(-2,3))
# Finite exact rational quotient checks supplement the general triangle proof.
count=0
for pstar,dstar,a,b in product(range(-3,4),range(-3,4),[F(-1,2),F(0),F(1,2)],[F(-1,2),F(0),F(1,2)]):
 if not dstar:continue
 pactual=F(pstar)+a;dactual=F(dstar)+b
 assert pactual*dstar-pstar*dactual==a*dstar-pstar*b
 EP=ED=F(1,2)
 lhs=abs(pactual/dactual-F(pstar,dstar))
 rhs=(EP+abs(F(pstar,dstar))*ED)/(abs(dstar)-ED)
 assert lhs<=rhs;count+=1
# Kernel-envelope certificate only; no current-rate onset is inferred.
N=600006;d=N//3-4
lower=sum(F(comb(2592,j),2592**j) for j in range(5))
assert lower>F(100,37)
assert 2*d>=154*2593
bound=20737**2*(64+1444*F(22,7)**2*N**6)*2592**2*F(37,100)**154
assert bound<F(1,10**12)
print(json.dumps({'arithmetic':'Gaussian integers and rational fractions','clifford_anticommutators':16,'six_plane_inner_products':36,'unitary_readouts':2,'source_row_squared_constants':[96,48,24,96],'rate_units_mu':{'kappa':str(rk),'e_upper':str(re),'P_delta_error_upper':str(num),'c2_squared':str(den),'relative_upper':str(num-den)},'quotient_finite_cases':count,'kernel_envelope_cutoff':N,'kernel_relative_bound_lt':'1/1000000000000','physical_relative_rate_onset':None,'physical_anchor_evaluated':False},sort_keys=True,indent=2))
