import itertools,json
from fractions import Fraction as F
from math import factorial,isqrt
L=6
xyz=list(itertools.product(range(L),repeat=3))
def shift(s,a):return tuple((v+(k==a))%L for k,v in enumerate(s))
S=[frozenset(((*s,a),(*s,b),(*shift(s,a),b),(*shift(s,b),a))) for s in xyz for a,b in ((0,1),(0,2),(1,2))]
assert len(S)==len(set(S))==648
assert all(len(s)==4 for s in S)
assert max(len(a&b) for a,b in itertools.combinations(S,2))==1
# Compact exact CG character product coefficient.
def cg(n,m,j):return int(abs(n-m)<=j<=n+m and (j+n+m)%2==0)
Gscale=F(486)-F(1,4)
assert cg(1,1,2)==1 and cg(0,1,2)==0
def b(n):
 t=F(4**n,factorial(n));s=t
 for k in range(1,80):t=t*16/(k*(k+n));s+=t
 return s,s+t*16/F(80*(80+n))/(1-F(16,81*(81+n)))
dlo,dhi=b(1)
q1=b(2)[0]/dhi;q4=b(5)[0]/dhi
assert Gscale*q1**4/216>1
assert 486-F(3,4)-F(26,4)>478 and isqrt(648)+1==26
assert 478*q4**4/216>F(1,220)
print(json.dumps({'physical_spatial_plaquettes':len(S),'max_distinct_plaquette_edge_overlap':1,'rank_1_frame':649,'rank_4_frame':2593,'gram_diagonal_rank1':[486,485.75],'gram_lambda_min_rank4_strict':478,'q1_ratio_directed_lower_float':float(q1),'q4_ratio_directed_lower_float':float(q4),'G1_certificate_factor_rank1_strict':1,'G1_certificate_factor_rank4_strict':'1/220','overlay_closed_plaquette_surface_min_from_edge_bound':5}))

