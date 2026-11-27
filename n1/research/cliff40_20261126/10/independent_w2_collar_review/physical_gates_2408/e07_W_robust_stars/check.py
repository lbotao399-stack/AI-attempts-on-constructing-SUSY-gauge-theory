from pathlib import Path
from contextlib import redirect_stdout
from fractions import Fraction as F
import sys,runpy,io,json,hashlib,numpy as np
sys.dont_write_bytecode=True
base=Path(sys.argv[1]);native=sys.argv[2];src=base/'e07_N6_W_plaquette_sign'/'check.py'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='6fe72cec6b526141145c5ee30e27bdd0f3bebe7cd3e11936b70ca6bd2722fd85'
old=sys.argv;sys.argv=[str(src),native,old[3],old[4]]
with redirect_stdout(io.StringIO()):h=runpy.run_path(str(src))
sys.argv=old
S=h['scale'];G=h['graph'](6,(1,0,0));x,fw,bw=G;V=len(x)
def check(q,m):
    B=[row.copy() for row in q]
    for i in range(3):B[i][i]-=m*S+72
    a,b,c=B[0];d,e=B[1][1:];f=B[2][2]
    return a>0 and a*d-b*b>0 and a*d*f+2*b*c*e-a*e*e-d*c*c-f*b*b>0
def star(qs):
    robust=[]
    for origin in range(V):
        M=[[0]*3 for _ in range(3)]
        for p in h['paths']:
            q=(1,0,0,0);s=origin
            for j,d in p:
                if d==1:a=qs[s][j];s=int(fw[s,j])
                else:s=int(bw[s,j]);a=h['conj'](qs[s][j])
                q=h['mul'](q,a)
            assert s==origin
            v=q[1:];w=sum(z*z for z in v);d=q[0]**2+w
            assert d
            for i in range(3):
                for j in range(3):M[i][j]+=(4*S*(w*(i==j)-v[i]*v[j]))//d
        assert check(M,4)
        robust.append(check(M,8))
    return np.array(robust)
r0=F(1,22);r1=F(1,16)
assert 4*r1*r1<=8*r0*r0 # sum inbound radius squares 4 r1² <= μ r0²
gamma=(F(51,250)-4*r0)**2/2
assert gamma-F(1,5184)>F(1,20000)
gain=(r1/r0)**3*(1-r1*r1/4)
assert gain>1
def decade_lower(x):
    # integer powers of ten only; no approximate floating log.
    approx=(x.numerator.bit_length()-x.denominator.bit_length())*30103//100000
    while F(10)**approx>=x:approx-=1
    while F(10)**(approx+1)<x:approx+=1
    return approx
states=[];out=[]
for j,path in enumerate(sys.argv[3:5]):
    a=np.load(path,allow_pickle=False);pin=hashlib.sha256(np.ascontiguousarray(a,dtype='<f8').tobytes()).hexdigest()
    assert pin==h['res'][j]['raw_sha256']
    qs=[[h['dy'](q0) for q0 in site] for site in a]
    states.append(qs);yes=star(qs);k=int(np.count_nonzero(yes))
    assert 0<k<V
    # each physical positive edge unique destination for each of four directions, even at seam
    wide=sum(int(yes[x0]) for x0 in fw.flat)
    assert wide==4*k
    out.append(dict(anchor=h['res'][j]['anchor'],raw_sha256=pin,odd_screw_robust_star_count=k,expanded_links=wide,
        actual_Haar_ratio_strict_lower=f'1e{decade_lower(gain**wide)}',
        uniform_overlap='uniform tube subset of robust tube; overlap is uniform tube',
        robust_star_mask_sha256=hashlib.sha256(yes.astype(np.uint8).tobytes()).hexdigest()))
ex=None
for i in range(V):
    for j in range(4):
        a,b=states[0][i][j],states[1][i][j]
        d=sum(u*v for u,v in zip(a,b));aa=sum(u*u for u in a);bb=sum(v*v for v in b)
        if (128*d)**2<127**2*aa*bb:
            ex=dict(site=x[i].tolist(),direction=j,projective_center_distance_strict_lower='1/8',
                actual_raw_positive_link_separation=True);break
    if ex:break
assert ex
print(json.dumps(dict(status='PASS',positive_Haar_tube_ratio_uses_exact_cap_monotonicity=True,
    max_radius='1/16',unexpanded_radius='1/22',W_strict_floor=str(gamma),
    accretivity_strict_floor_at_m_minus_1_over_5184='1/20000',
    odd_screw=out,different_canonical_robust_product_tubes_disjoint=ex,
    gauge_orbit_saturated_overlap_not_claimed=True,normalized_physical_mass_claimed=False,
    N6_factor_run=False),indent=2))

