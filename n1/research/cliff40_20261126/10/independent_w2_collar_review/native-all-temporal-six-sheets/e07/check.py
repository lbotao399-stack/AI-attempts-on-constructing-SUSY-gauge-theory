from fractions import Fraction as F
from math import factorial,log
import json
h=F(1,32); delta=2*h
# Exact squared L2 norm of a quadratic with value 1 at 0 is minimized
# against weight u^2 by P=1-3u+(21/10)u^2.
gram=[[F(1,3+i+j) for j in range(3)] for i in range(3)]
P=[F(1),F(-3),F(21,10)]
v=[sum(a*b for a,b in zip(row,P)) for row in gram]
assert v==[F(1,300),0,0]
assert F(1,2)*(1-h*h)>h
k=F(2)*h*h/(900*(1+h*h)**4)
f00=(1+2*delta/3)**(-12)
Y=(1-delta)/(1+delta)
assert f00==F(24,25)**12 and Y==F(15,17)
assert sum(F(1,factorial(j)) for j in range(5))+F(1,120)*F(6,5)<F(11,4)
C=F(4,11)**2*f00*Y*k
assert C>F(154,10**9)
def I(j,z):
 return F(4**(2*z+j),factorial(z)*factorial(z+j))
def Ib(j,k=25):
 S=sum(I(j,z) for z in range(k+1))
 return S,S+I(j,k+1)/(1-F(16,(k+2)*(k+j+2)))
R=Ib(2)[1]/Ib(1)[0]
assert R<F(81925,100000)
m0_floor=F(32,10**12)
wS1=C*486*m0_floor/R**4
assert wS1>F(53,10**16)
actual_required=F(103,10**30)
bound=5*10**13
assert F(53,10**16)/bound>actual_required
print(json.dumps(dict(weighted_quadratic_L2_min="1/300", Wilson_log_comparison=2, F00_lower=float(f00),Y_relative=float(Y),same_Wilson_matrix_ratio_lower=float(C),normalized_spatial_floor_lower=float(wS1),sufficient_actual_Z_root_over_S1=bound,display_log_Z_over_S1_6_cap=6*log(bound))))
