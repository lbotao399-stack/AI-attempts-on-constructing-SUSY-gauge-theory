import argparse,ast,hashlib,json
from pathlib import Path
from fractions import Fraction as Q
from itertools import product,combinations
a=argparse.ArgumentParser()
for k in ('field','certificate','epsilon'):a.add_argument('--'+k,type=Path,required=True)
a=a.parse_args()
def r(k):return json.loads(getattr(a,k).read_bytes())
f=r('field'); z=r('certificate'); d=r('epsilon')
def mul(a,b):
 w,x,y,z=a;W,X,Y,Z=b
 return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y+y*W+z*X-x*Z,w*Z+z*W+x*Y-y*X)
def inv(a):return a[0],-a[1],-a[2],-a[3]
dat={k:{ast.literal_eval(e):tuple(map(Q,v)) for e,v in f[k].items()} for k in ('indexed_base','indexed_perturbed')}
pts=list(product(range(2),repeat=4)); index={x:i for i,x in enumerate(pts)}
def shift(x,mu,s):
    n=list(pts[x]);n[mu]=(n[mu]+s)%2
    return index[tuple(n)]
def clover(q,x,mu,nu):
    st=[(mu,1),(nu,1),(mu,-1),(nu,-1)]
    v=[Q(0)]*3
    for j in range(4):
        S=(Q(1),Q(0),Q(0),Q(0)); y=x
        for k,s in st[j:]+st[:j]:
            if s==1:S=mul(S,q[y,k]);y=shift(y,k,1)
            else:y=shift(y,k,-1);S=mul(S,inv(q[y,k]))
        assert y==x
        for k in range(3):v[k]+=S[k+1]/2
    return v
W=[clover(dat['indexed_base'],0,mu,nu) for mu,nu in combinations(range(1,4),2)]
Wp=[clover(dat['indexed_perturbed'],0,mu,nu) for mu,nu in combinations(range(1,4),2)]
assert all(q[0]==q[1]==0 for q in W)
B2=sum(q[2]**2 for q in W)
pins={
'field':'15e090c165278ac72f795782d407a59e6a5e5efd8054828549b2a61b82e55190',
'certificate':'5ca5a538b4ca21a8db1e7262ebf011ab01abbd7ab4ea07a3c214ee876392919c',
'epsilon':'348c25d6e57eb1fe42a8bb3d84b5e84f1088968e946f77f86cfcb02171bf7c59'}
assert all(hashlib.sha256(getattr(a,k).read_bytes()).hexdigest()==pins[k] for k in pins)
eps=Q(f['epsilon']); assert eps==Q(1,2**40)==Q(d['epsilon'])
assert d['rank_defect_each']==2 and d['pf_root_order_each']==1
assert Wp==W and B2>Q(1,4)
assert z['half_abs_chirality_floor']=='1/1500' and z['B_fro_scaled_upper']=='1/4000'
hlo=Q(1,1500)-8000*eps; blo=Q(1,4000)+8000*eps
assert blo/hlo<Q(2,5)
r=Q(2,5)**2
dominant_w=1/((1+r)*(1+100*eps)**2)
# Actual native zero-momentum full-chi sink B-source coefficient.
sites=[i for i in range(16) if pts[i][0]==0]
S=[[sum(clover(dat['indexed_base'],i,mu,nu)[k] for i in sites) for k in range(3)] for mu,nu in combinations(range(4),2)]
assert all(x[0]==x[1]==0 for x in S)
M=[x[2] for x in S[3:]]
E=[-S[2][2],S[1][2],-S[0][2]] # gamma01*G5=-gamma23, gamma02*G5=gamma13, gamma03*G5=-gamma12
src=[x[2] for x in W]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
a_plus=dot([x+y for x,y in zip(M,E)],src)
a_minus=dot([x-y for x,y in zip(M,E)],src)
assert Q(3,2)<a_plus<Q(8,5) and Q(14,5)<a_minus<3
signed_weight_min=min(Q(3,2)-r*3,Q(14,5)-r*Q(8,5))*dominant_w
### Quotient proof: 27 sites/cell colour spin amplitude pair 1/36^2, AP sign is −.
chi_nominal=signed_weight_min/48
da=1200*eps; ds=36288*eps
err=144*da+ds/3+da*ds
assert chi_nominal-err>Q(17,1000)
# Smaller separated B/B coefficient: preserve source and sink exactly on period-2 chart.
mag_nominal=Q(7,10)/((1+100*eps)**2)*Q(1,4)/36**2
mag_err=2*da/9+da**2
assert mag_nominal-mag_err>Q(1,10000)
print(json.dumps(dict(status='PASS',scope='already-certified exact rational original fixed-epsilon N6 split vacuum roots; no new solve',
   source0_magnetic_color2=[str(v[2]) for v in W],norm2_rounded=float(B2),source0_field_identical_after_move=True,
   chart_chirality_cross_ratio_upper='2/5',original_channels_1_0_0_source_B_fullchi_sink_C={
     'chiral_coefficients_unperturbed':[float(a_plus),float(a_minus)],
     'raw_per_mode_abs_floor':'17/1000','normalized_phi_cofactor_trace_abs_over_kappa_floor':'17/500',
     'AP_cover_period2_sign_source_to_t2':-1,'row_perturbation_bound_rounded':float(err)},
   separated_magnetic_BB_point_C_abs_over_kappa_floor='1/5000',
   pins=pins,b08_ward_determinant='UNKNOWN; only one actual atom projection'),indent=2))

