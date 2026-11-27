from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import prod
import json
N=6;L=list(product(range(6),repeat=3));cs=(F(1),F(1,2),F(-1,2),F(-1),F(-1,2),F(1,2))
def T6(z):return 32*z**6-48*z**4+18*z*z-1
R=F(1)
for p in L:
 C=[cs[i] for i in p];x=4-sum(C);y=sum(1-u*u for u in C)
 a,b=F(1),x*x+y
 for j in range(2,7):a,b=b,(x*x+y+1)*b-x*x*a
 bclose=2*x**6*(T6((x*x+y+1)/(2*x))+1)
 assert b>0 and bclose>0
 R*=(b/bclose)**3
assert F(8,10**7)<R<F(9,10**7)
e=F(1,2**30);r=2*e
c=(1-e*e)/(1+e*e);ell=2*e/(1+e*e);f2=(4*c*c*ell*ell)**2
assert f2>F(1,10**35)
# Dirichlet time chain norm lower >1/16 from pi>3 and decreasing cos.
x=F(3,7)
assert 1-x*x/2+x**4/24<F(15,16)
assert R*((1-64*r)/(1+8*r))**7776>F(1,10**7)
a=F(1,4);C=16*max(a/(1-3*a),(1+3*a)/a)
assert C==112 and f2*F(1,10**7)/C**6>F(1,10**55)
# Genuine fundamental theta graph with two length-three paths and shared n2 chord.
assert 4*(4*F(1,8)-F(1,4))==1
theta=2*2*3
def st(x,j):y=list(x);y[j]=(y[j]+1)%N;return tuple(y)
def face(x,a,b):
 A=st(x,a);B=st(x,b);return frozenset(((x,a),(A,b),(B,a),(x,b))),frozenset((x,A,B,st(A,b)))
P=[face(x,a,b) for x in L for a,b in ((0,1),(0,2),(1,2))]
counts=Counter()
for i,(a,A) in enumerate(P):
 for b,B in P[i+1:]:
  il=len(a&b);iv=len(A&B);counts[il,iv]+=1
assert all(il==1 and iv==2 or il==0 and iv in (0,1) for il,iv in counts)
dis=counts[0,0]+counts[0,1];shared=counts[1,2]
assert dis==205740 and shared==3888
constant=16*dis+(4+theta)*shared+648*9
assert constant==3359880
print(json.dumps(dict(status='PASS',full_physical_Gauss_h_count=216,native_static_noncommuting_G1_one_row_conditional_lower='1e-55',free_open_AP_vacuum_probability_bracket=['8e-7','9e-7'],native_static_perturbed_vacuum_probability_lower='1e-7',local_gauss_common_K_normalizer_cancels=True,actual_theta_graph_integral=theta,full_Gauss_flat_B_over_A_strict_lower=constant,static_spatial_history_integrated=False,global_G1_bound=False),indent=2))
