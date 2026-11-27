import json,math
from fractions import Fraction as F
def gap(n,t,o=0,r=2):
    d=(t-o)%n
    return max(0,min(d,n-d)-r)
def ceil(z):return -((-z.numerator)//z.denominator)
def first(cuts,delta,strict=False):
    step=math.lcm(2,*(f.denominator for f in cuts))
    for n in range(step,2048,step):
        cell=[int(f*n) for f in cuts]; G=[gap(n,t) for t in cell]
        if min(G)>=ceil(delta*n) and (not strict or min(G)>0):return n,cell,G
    return None
a=F(1,6); b=F(1,3); mid=F(1,2)
tbl={}
for cuts in ((mid,),(b,mid),(a,b,mid)):
    cases={'strict_positive':first(cuts,F(0),True)}
    for d in (F(1,24),F(1,12),F(1,6),F(1,4),F(1,3),F(1,2)):
        cases[str(d)]=first(cuts,d)
    tbl['+'.join(map(str,cuts))]=cases
assert tbl['1/6+1/3+1/2']['strict_positive']==(18,[3,6,9],[1,4,7])
assert tbl['1/6+1/3+1/2']['1/12']==(24,[4,8,12],[2,6,10])
assert tbl['1/6+1/3+1/2']['1/6'] is None
assert tbl['1/2']['1/12']==(6,[3],[1])
assert tbl['1/2']['1/4']==(8,[4],[2])
assert tbl['1/2']['1/3']==(12,[6],[4])
assert [t for t in range(6) if gap(6,t)>0]==[3]
size={}
for n in (6,8,12,18,24):
    # actual original hypercubic geometry, even native Schur.
    V=n**4; one=12*V; ne=one//2
    size[n]=dict(even_matrix_dim=ne,even_complex128_dense_bytes=16*ne**2,
        rhs_one_origin_per_mass=12,rhs_original_even_origins_on_one_time=6*n**3,
        all_spatial_origin_rhs_on_one_time=12*n**3,
        supports_gap_L_over_12=[t for t in range(n) if gap(n,t)>=ceil(F(n,12))])
print(json.dumps(dict(status='PASS',n_structure='even AP; fixed aspect ratio a=L/N; complete D4 halo two time sites; fixed B point source',
    minimum_simultaneous_sizes=tbl,scales=size,
    scope='exact integer schedule, no fields or solver, no mass tuning or continuum claim'),indent=2))

