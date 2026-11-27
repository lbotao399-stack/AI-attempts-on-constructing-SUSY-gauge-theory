from pathlib import Path
from fractions import Fraction as F
import sys,json,hashlib,numpy as np
sys.dont_write_bytecode=True
sign=Path(sys.argv[1])
assert hashlib.sha256(sign.read_bytes()).hexdigest()=='3f0eda10d8891199627996eb8dad50f9fedc24af18139b1d57562dbad558bc00'
s=json.loads(sign.read_text()); assert s['W_strict_lower']=='1/48' and not s['N6_numeric_factor_run']
assert all(g['all_site_Q_gt']=='4' and g['min_max_link_traversals']==[24,24] for a in s['native_N6'] for g in a['geometries'])
def mul(q,r):
    a,b,c,d=q;e,f,g,h=r
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g+c*e+d*f-b*h,a*h+d*e+b*g-c*f)
def C(q):return q[0],-q[1],-q[2],-q[3]
def neg(q):return tuple(-x for x in q)
def norm(q):return sum(x*x for x in q)
def d2(q,r):
    assert norm(q)==norm(r) and norm(q)>0
    return min(norm(tuple(x-y for x,y in zip(q,r))),norm(tuple(x+y for x,y in zip(q,r))))/norm(q)
def adj(q):
    w,x,y,z=q;s=norm(q);v=(x,y,z);X=((0,-z,y),(z,0,-x),(-y,x,0))
    return [[((2*w*w-s)*(i==j)+2*v[i]*v[j]+2*w*X[i][j])/s for j in range(3)] for i in range(3)]
def mm(a,b):return [[sum(x*y for x,y in zip(u,v)) for v in zip(*b)] for u in a]
raws=[]
for j,(v,cert) in enumerate(zip((sys.argv[2],sys.argv[3]),s['native_N6'])):
    a=np.load(v,allow_pickle=False)
    assert a.shape==(1296,4,4) and a.dtype==np.float64 and np.isfinite(a).all()
    assert hashlib.sha256(np.ascontiguousarray(a,dtype='<f8').tobytes()).hexdigest()==cert['raw_sha256']
    # t=5 x=1 spatial rest 0, odd screw reaches t=0,x=2: same local endpoint covariance law.
    slot=((5*6+1)*6)*6
    q=tuple(F(float(x)) for x in a[slot,0])
    t=F(1,100);u=((1-t*t)/(1+t*t),2*t/(1+t*t),F(0),F(0))
    g=(F(3,5),F(0),F(4,5),F(0));h=(F(5,13),F(0),F(0),F(12,13))
    p=mul(u,q)
    l=mul(mul(g,q),C(h));r=neg(mul(mul(g,p),C(h)))
    assert norm(u)==norm(g)==norm(h)==1
    assert d2(q,p)==d2(l,r)==2*(1-u[0]) and d2(q,p)<F(1,22**2)
    assert adj(q)==adj(neg(q)) and adj(p)==adj(neg(p))
    assert adj(l)==mm(mm(adj(g),adj(q)),adj(C(h)))
    assert adj(r)==mm(mm(adj(g),adj(p)),adj(C(h)))
    raws.append(dict(anchor=cert['anchor'],raw_sha=cert['raw_sha256'],
        screw_temporal_edge=[[5,1,0,0],[0,2,0,0]],
        exact_gauge_center_equal_distance_squared=str(d2(q,p))))
assert F(51,250)**2<F(1,24) and F(1,5)**2<F(1,24)
wide=(F(51,250)-F(4,22))**2/2
narrow=(F(1,5)-F(4,128))**2/2
assert wide==F(3721,15125000) and narrow==F(729,51200)
assert wide-F(1,5184)>F(1,20000)
assert narrow>F(1,80)
assert 80*22**3<10**6 and 80*128**3<10**9
print(json.dumps(dict(status='PASS',per_link_metric='min_{±} Euclidean distance of unit quaternions',
    verified_both_anchor_seam_covariances=raws,
    wide=dict(radius='1/22',W_strict_floor=str(wide),native_negative_mass='-1/5184',
              accretivity_strict_floor_at_native_mass='1/20000',
              product_Haar_lower='1e-31104',unnormalized_signed_tube_weight_floor='1e-31104 exp(-124416) (1/20000)^7776'),
    narrow=dict(radius='1/128',W_strict_floor=str(narrow),contains_mass='-1/80',product_Haar_lower='1e-46656'),
    normalized_ensemble_mass_claimed=False,N6_factor_run=False),indent=2))

