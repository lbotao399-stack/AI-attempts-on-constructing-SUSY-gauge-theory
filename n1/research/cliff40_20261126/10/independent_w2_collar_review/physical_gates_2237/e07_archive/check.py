from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
import sys,hashlib,json,numpy as np
sys.dont_write_bytecode=True
p=Path(sys.argv[1])
assert hashlib.sha256((p/'wilson_gauge.py').read_bytes()).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
sys.path.insert(0,str(p));from wilson_gauge import geometry,curvature
geo=geometry(6);xyz,fw,bw=geo; V=len(xyz)
lut={tuple(map(int,z)):i for i,z in enumerate(xyz)}
def screw(d):
    h=fw.copy();k=bw.copy()
    for i,(t,*x) in enumerate(xyz.tolist()):
        if t==5:h[i,0]=lut[(0,)+tuple((x[j]+d[j])%6 for j in range(3))]
        if t==0:k[i,0]=lut[(5,)+tuple((x[j]-d[j])%6 for j in range(3))]
    for j in range(4):assert np.array_equal(k[h[:,j],j],np.arange(V))
    for i,j in combinations(range(4),2):assert np.array_equal(h[h[:,i],j],h[h[:,j],i])
    return xyz,h,k
tw=screw((1,1,0));odd=screw((1,0,0))
par=xyz.sum(axis=1)%2
assert all(np.array_equal(par[tw[1][:,i]],1-par) for i in range(4))
assert sum(par[odd[1][:,0]]==par)==216
mismatch=sum(np.sum((par[odd[1][odd[1][:,i],j]]==1)&(par==0)) for i in range(4) for j in range(4) if i!=j)
assert mismatch
def mul(q,r):
    a,b,c,d=q;e,f,g,h=r
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g+c*e+d*f-b*h,a*h+d*e+b*g-c*f)
def inv(q):return q[0],-q[1],-q[2],-q[3]
def norm(q):return sum(x*x for x in q)
def cross(x,y):return (x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0])
def leaf(U,G,x,i,j):
    _,fw,bw=G;a=int(fw[x,i]);b=int(fw[x,j])
    z=[U[x][i],U[a][j],inv(U[b][i]),inv(U[x][j])]
    q=(F(1),F(0),F(0),F(0))
    g=F(1)
    for l in z:q=mul(q,l);g*=norm(l)
    return q,g
def root(x):
    n=10**40;b=isqrt(x.numerator*n*n//x.denominator)
    assert b>0
    return F(b,n),F(b+1,n)
def real(U,G,x,i,j):
    q,g=leaf(U,G,x,i,j);l,h=root(g)
    return min(q[0]/l,q[0]/h),max(q[0]/l,q[0]/h)
out=[]
for name,path in [('U700050',Path(sys.argv[2])),('U819000-0',Path(sys.argv[3]))]:
    u=np.load(path,allow_pickle=False);assert u.shape==(V,4,4) and u.dtype==np.float64 and np.isfinite(u).all()
    rawsha=hashlib.sha256(np.ascontiguousarray(u,dtype='<f8').tobytes()).hexdigest()
    assert rawsha=={"U700050":"f4dfe913167fb602347fab4a075cc0e635a1828f8ac57e833af2c316688cbe5d","U819000-0":"dfbc1f758c478ced98739b92e58d440b8faa3d7dae791b76a1ee37e20c551ee8"}[name]
    U=[[[F(float(c)) for c in l] for l in site] for site in u]
    assert min(norm(l) for site in U for l in site)>0
    axes=[leaf(U,geo,0,i,j)[0][1:] for i,j in combinations(range(1,4),2)]
    witnesses=[(i,j,cross(axes[i],axes[j])) for i,j in combinations(range(3),2)]
    i,j,z=max(witnesses,key=lambda t:max(map(abs,t[2])))
    assert max(map(abs,z))>F(1,10**8)
    # Only temporal-plaquette base t=5 changes in screw glue.
    dl=dh=F(0)
    for x in range(V):
        if xyz[x,0]!=5:continue
        for j in range(1,4):
            l0,h0=real(U,geo,x,0,j);l1,h1=real(U,tw,x,0,j)
            dl+=l0-h1;dh+=h0-l1
    u=u/np.linalg.norm(u,axis=2,keepdims=True)
    _,s0=curvature(u,geo);_,s1=curvature(u,tw)
    assert abs((s1-s0)-float((dl+dh)/2))<1e-9
    assert dl>1 or dh<-1
    def outward(x,k):
        den=10**10;y=x*den
        return float(F(y.numerator//y.denominator+k,den))
    out.append(dict(anchor=name,raw_sha256=rawsha,source_file_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
        exact_raw_loop_cross_abs_floor=float(max(map(abs,z))),literal_twisted_action_minus_untwisted=[outward(dl,0),outward(dh,1)],
        mass='0',orig_AP_Pf_sign=1,screw_AP_Pf_sign=1,orig_P_Pf_sign=1,screw_P_Pf_sign=1))
print(json.dumps(dict(status='PASS',tested_twist=[1,1,0],native_majorana_size=12*V,pf_hop_scaling_exponent=6*V,
    odd_shift_preserves_checkerboard=False,odd_shift_invalid_forward_two_hop_examples=int(mismatch),
    logabs_pf_factored=False,absolute_thermal_normalization_verified=False,anchors=out),indent=2))
