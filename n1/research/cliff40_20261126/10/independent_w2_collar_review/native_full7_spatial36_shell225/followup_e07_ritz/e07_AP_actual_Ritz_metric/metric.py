import itertools,json
from fractions import Fraction as F
from math import factorial
L=6;S=list(itertools.product(range(L),repeat=3))
def up(x,d):return tuple((a+(i==d))%6 for i,a in enumerate(x))
P=[]
for x in S:
 for a,b in ((0,1),(0,2),(1,2)):
  ya,yb=up(x,a),up(x,b)
  P.append((frozenset(((x,a),(x,b),(ya,b),(yb,a))),frozenset((x,ya,yb,up(ya,b)))))
assert len(P)==648
for i,(p,r) in enumerate(P):
 adj=[q for q,s in P if len(p&q)==1]
 assert len(adj)==12 and all(len(p&q)<=1 for j,(q,s) in enumerate(P) if i!=j)
 assert all(len(r&s)==2 for q,s in P if len(p&q)==1)
def b(n):
 t=F(4**n,factorial(n)); s=t
 for k in range(1,80):t=t*16/(k*(k+n));s+=t
 return s,s+t*16/F(80*(80+n))/(1-F(16,81*(81+n)))
def iv(n):
 d,D=b(1);a,A=b(n+1);return a/D,A/d
a,A=iv(1);z,Z=iv(2)
cut=F(1,2)/Z**4+F(3,4)*635/A**8+12/A**6*(F(3,16)+F(9,16)/Z)
eps=F(3,32)/a**6*(1/z-1)
assert cut-12*eps>2390 and F(486)/a**4<1080
gain=(1+F(1080*4*648,2390))**6
assert gain<3*10**18
print(json.dumps({'D00_numeric_upper':float(F(486)/a**4),'D_PP_numeric_lower':float(cut),'adjacent_offdiag_abs_upper':float(eps),'D_plaquette_block_lower_gt':2390,'conditional_joint_scalar_matrix_ceiling_vs_first_Ritz_sixth_power':float(gain),'Bessel_bounds_exact_Fraction':True,'true_offdiagonal_location_max_neighbors':12,'required_denominator_ratio_ceiling_for_1e_minus160':'3e+178'}))

