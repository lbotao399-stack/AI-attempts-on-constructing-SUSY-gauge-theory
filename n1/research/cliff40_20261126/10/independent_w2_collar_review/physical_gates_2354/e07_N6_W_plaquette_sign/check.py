from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
import hashlib,sys,json,time,numpy as np
sys.dont_write_bytecode=True
native=Path(sys.argv[1]);src=native/'wilson_gauge.py'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e'
sys.path.insert(0,str(native));from wilson_gauge import geometry
scale=1<<48
def mul(q,r):
    a,b,c,d=q;e,f,g,h=r
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g+c*e+d*f-b*h,a*h+d*e+b*g-c*f)
def conj(x):return x[0],-x[1],-x[2],-x[3]
def dy(a):
    l=[float(x).as_integer_ratio() for x in a];s=max(v for _,v in l)
    assert all(s%v==0 for _,v in l)
    q=tuple(x*(s//v) for x,v in l)
    assert any(q)
    return q
def graph(N,d):
    x,f,b=geometry(N);idx={tuple(v):i for i,v in enumerate(x.tolist())}
    for i,(t,*u) in enumerate(x.tolist()):
        if t==N-1:f[i,0]=idx[(0,)+tuple((u[j]+d[j])%N for j in range(3))]
        if t==0:b[i,0]=idx[(N-1,)+tuple((u[j]-d[j])%N for j in range(3))]
    for j in range(4):
        assert np.array_equal(b[f[:,j],j],np.arange(len(x)))
    for j,k in combinations(range(4),2):assert np.array_equal(f[f[:,j],k],f[f[:,k],j])
    return x,f,b
paths=[]
for i,j in combinations(range(4),2):
    p=[(i,1),(j,1),(i,-1),(j,-1)]
    paths.extend(p[k:]+p[:k] for k in range(4))
assert len(paths)==24
def analyze(qs,N,d,minimum):
    x,f,b=graph(N,d);V=len(x);cnt=np.zeros((V,4),np.int32)
    fails=0;margin=None;sha=hashlib.sha256()
    for r in range(V):
        M=[[0]*3 for _ in range(3)]
        for p in paths:
            q=(1,0,0,0);e=r;wrap=0
            for j,s in p:
                if s>0:
                    uid=e;e=int(f[e,j]);a=qs[uid][j]
                else:
                    e=int(b[e,j]);uid=e;a=conj(qs[uid][j])
                if j==0 and x[uid,0]==N-1:wrap+=1
                cnt[uid,j]+=1;q=mul(q,a)
            assert e==r and wrap%2==0
            v=q[1:];ss=sum(z*z for z in v);norm=q[0]*q[0]+ss;assert norm>0
            for i in range(3):
                for j in range(3):M[i][j]+=(4*scale*(ss*(i==j)-v[i]*v[j]))//norm
        assert all(M[i][j]==M[j][i] for i in range(3) for j in range(3))
        # Q-M/scale entrywise [0,24/scale); row-sum error < 72/scale.
        # Require Sylvester of integer center minus (mu*scale+72)I.
        assert F(minimum)*scale==int(F(minimum)*scale)
        for j in range(3):M[j][j]-=int(F(minimum)*scale)+72
        a,b0,c=M[0];d0,e=M[1][1:];f0=M[2][2]
        det=a*d0*f0+2*b0*c*e-a*e*e-f0*b0*b0-d0*c*c
        checks=(a,a*d0-b0*b0,det)
        if min(checks)<=0:fails+=1
        else:margin=min(det,margin) if margin is not None else det
        sha.update(str(checks).encode()+b'\n')
    assert np.min(cnt)==np.max(cnt)==24
    return dict(geometry_shift=list(d),exact_sites=V,all_rooted_loops=24*V,
        min_max_link_traversals=[int(np.min(cnt)),int(np.max(cnt))],
        plaquette_AP_phase_even_every_loop=True,all_site_Q_gt=str(minimum) if not fails else None,
        local_Gram_floor_failures=fails,Sylvester_data_sha256=sha.hexdigest())
res=[]
for path,name,pin in [(Path(sys.argv[2]),'U700050','f4dfe913167fb602347fab4a075cc0e635a1828f8ac57e833af2c316688cbe5d'),
                      (Path(sys.argv[3]),'U819000-0','dfbc1f758c478ced98739b92e58d440b8faa3d7dae791b76a1ee37e20c551ee8')]:
    u=np.load(path,allow_pickle=False);assert u.shape==(1296,4,4) and u.dtype==np.float64 and np.isfinite(u).all()
    assert hashlib.sha256(np.ascontiguousarray(u,dtype='<f8').tobytes()).hexdigest()==pin
    qs=[[dy(a) for a in site] for site in u]
    out=[]
    for d in ((1,0,0),(1,1,0),(0,0,0)):
        t=time.monotonic();z=analyze(qs,6,d,4)
        assert z['local_Gram_floor_failures']==0
        z['certificate_seconds']=time.monotonic()-t
        out.append(z)
    res.append(dict(anchor=name,raw_sha256=pin,geometries=out))
# Exact same noncommuting N2 toy as original #160 odd-screw checker.
x,_,_=geometry(2);d={tuple(a):j for j,a in enumerate(x.tolist())}
qs=[[ (5,0,0,0) for _ in range(4)] for _ in range(16)]
qs[0][1]=(3,4,0,0);qs[0][2]=(3,0,4,0);qs[d[(1,0,0,0)]][0]=(3,0,0,4)
small=analyze(qs,2,(1,0,0),4)
assert small['local_Gram_floor_failures']>0
m=F(-1,5184);gap=F(1,48)
assert gap+m==F(107,5184)
print(json.dumps(dict(status='PASS',native_N6=res,negative_native_mass=str(m),W_strict_lower=str(gap),
    archived_mass_accretivity_floor=str(gap+m),independent_pointwise_Pf_sign='+ through m>-1/48 on tested fields/charts only',
    N2_same_local_criterion_does_not_certify=small,N6_numeric_factor_run=False,full_ensemble_orientation_certified=False),indent=2))

