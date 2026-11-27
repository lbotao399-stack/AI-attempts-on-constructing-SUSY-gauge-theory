from pathlib import Path
from contextlib import redirect_stdout
from fractions import Fraction as F
from itertools import product
import sys,runpy,io,hashlib,json,time,numpy as np
sys.dont_write_bytecode=True
base=Path(sys.argv[1]);native=Path(sys.argv[2]);old=sys.argv
src=base/'e07_sparse_residual_gate'/'check.py'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='f090a2647cd8ece2e8400e0d2002638eb46bec7520ff8f5beae28fa725a6311b'
sys.argv=[str(src),str(native),str(base/'e07_outward_native_logpf'/'check.py'),str(base/'e07_odd_screw_full_pf'/'check.py')]
with redirect_stdout(io.StringIO()):r=runpy.run_path(str(src))
sys.argv=old; z=r['z']
from ward_sample import PROJECTORS,GAMMA,shifts
from wilson_gauge import geometry
zero=(F(0),F(0))
def Q(x):return F(float(x.real)),F(float(x.imag))
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def neg(a):return -a[0],-a[1]
def rmat(A,B):return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def cmat(A,B):return [[sumQ(mul(a,b) for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def sumQ(seq):
    a=zero
    for v in seq:a=add(a,v)
    return a
def qarray(A):return [[Q(z) for z in row] for row in A]
Zspin=qarray(np.eye(4));P=[qarray(p) for p in PROJECTORS]
C=qarray(np.kron(GAMMA[0]@GAMMA[2],np.eye(3)))
sp={}
for l in (1,2,3):
    for code in product(range(8),repeat=l):
        a=Zspin
        for k in code:a=cmat(a,P[k])
        a=[[(x*(-F(1,4**(l-1))),y*(-F(1,4**(l-1)))) for x,y in row] for row in a]
        if any(v!=zero for row in a for v in row):sp[code]=a
def setup(N):
    x,fw,bw=geometry(N); ix={tuple(a):k for k,a in enumerate(x.tolist())}
    for i,(t,s,u,v) in enumerate(x.tolist()):
        if t==N-1:fw[i,0]=ix[(0,(s+1)%N,u,v)]
        if t==0:bw[i,0]=ix[(N-1,(s-1)%N,u,v)]
    w=np.asarray([a[:,k] for k in range(4) for a in (fw,bw)]);return (x,fw,bw),w,x.sum(axis=1)%2,ix
def adj(q):
    w,x,y,z=q;s=sum(i*i for i in q)
    if not s:raise ArithmeticError('zero raw quaternion')
    V=(x,y,z);X=((0,-z,y),(z,0,-x),(-y,x,0))
    A=[[((2*w*w-s)*int(i==j)+2*V[i]*V[j]+2*w*X[i][j])/s for j in range(3)] for i in range(3)]
    assert rmat(A,list(zip(*A)))==[[F(int(i==j)) for j in range(3)] for i in range(3)]
    return A
def builder(raw,N,AP,rational=False):
    G,w,par,ix=setup(N)
    cache={}
    def R(k,i):
        key=(k,i)
        if key in cache:return cache[key]
        if k%2:
            a=R(k^1,int(w[k,i]));A=list(zip(*a))
        else:
            q=raw[i][k//2] if rational else [F(float(x)) for x in raw[i,k//2]]
            A=adj(q)
            if AP and k==0 and G[0][i,0]==N-1:A=[[-v for v in row] for row in A]
        cache[key]=A;return A
    def row(e):
        assert par[e]==0
        D={e:[[ (F(4*int(i==j)),F(0)) for j in range(12)] for i in range(12)]}; paths={}
        for code,spin in sp.items():
            s=e;ids=[]; ps=[]
            for k in code:ids.append(s);s=int(w[k,s]);ps.append(par[s])
            if ps!=[1]*(len(code)-1)+[0]:continue
            paths.setdefault(len(code),[]).append(s)
            a=R(code[0],ids[0])
            for k,j in zip(code[1:],ids[1:]):a=rmat(a,R(k,j))
            if s not in D:D[s]=[[zero]*12 for _ in range(12)]
            B=D[s]
            for i in range(12):
                for j in range(12):
                    u,v=spin[i//3][j//3];fac=a[i%3][j%3]
                    B[i][j]=add(B[i][j],(u*fac,v*fac))
        return D,paths
    return row,G,w,par,ix
def directed(A):
    c=np.empty((12,12),complex);e=np.empty((12,12,2));lo=np.empty_like(e);hi=np.empty_like(e)
    for i in range(12):
        for j in range(12):
            f=A[i][j];a=[float(v) for v in f];c[i,j]=complex(*a)
            for l in range(2):
                v=f[l];x=a[l];f0=F(x)
                lo[i,j,l]=np.nextafter(x,-np.inf) if f0>v else x
                hi[i,j,l]=np.nextafter(x,np.inf) if f0<v else x
                d=abs(v-f0)
                e[i,j,l]=np.nextafter(float(d),np.inf) if d else 0.
                assert F(lo[i,j,l])<=v<=F(hi[i,j,l]) and F(e[i,j,l])>=d
    return c,e,lo,hi
ts=base/'e07_tiled_rcm_residual'/'check.py'
assert hashlib.sha256(ts.read_bytes()).hexdigest()=='aca451a0bc83ca4e4d6a69a90fc5895352290c9ac42077107f435f525d5c7e3d'
sys.argv=[str(ts),str(base),str(native)]
with redirect_stdout(io.StringIO()):tiled=runpy.run_path(str(ts))
sys.argv=old
out=[]
for AP in (True,False):
    raw=[[[F(int(v),5) for v in l] for l in site] for site in z['raw']]
    row,g,w,p,ix=builder(raw,2,AP,rational=True)
    D,A=z['make'](z['geo'](1),AP);ex,td=r['exactS'](D,z['ep'],z['op'])
    E=np.flatnonzero(p==0);err=0.;blocks=0
    MC=np.zeros((96,96),complex); ME=np.zeros((96,96,2))
    for i,x in enumerate(E):
        B,_=row(int(x))
        for j,y in enumerate(E):
            if int(y) not in B:assert not any(np.any(a[12*i:12*i+12,12*j:12*j+12]) for a in ex);continue
            a=B[int(y)];c,e,_,_=directed(a);blocks+=1;err=max(err,float(np.max(e)))
            MC[12*i:12*i+12,12*j:12*j+12]=c;ME[12*i:12*i+12,12*j:12*j+12]=e
            for d in range(12):
                for k in range(12):
                    assert a[d][k]==tuple(F(int(x[12*i+d,12*j+k]),td) for x in ex)
    # Actual tiled N2 input use: supply center/radius callback instead of raw-difference evaluation.
    # The existing tiled reference constructs fractions for its fallback; this callback never uses them.
    cands=[];n=len(E)
    for i in range(n):
        si=slice(12*i,12*i+12)
        for j,S in enumerate((MC.real,MC.imag)):
            cands.append((S[si].reshape(12,n,12).transpose(1,0,2),ME[si,:,:,][...,j].reshape(12,n,12).transpose(1,0,2)))
    idx=iter(cands);seen=0
    def use_radius(d,ignored):
        global seen
        c,e=next(idx);assert np.array_equal(d,c)
        seen+=1
        return e
    with np.errstate(divide='ignore',invalid='ignore',over='ignore'):
        L,U=r['blocklu'](MC);rows,arena=tiled['pack'](L,U)
        f=tiled['eval_row']; gg=f.__globals__; olddif=gg['up_diff']
        try:
            gg['up_diff']=use_radius
            R,ns,_,_,_=f(ex,td,rows,arena)
        finally:gg['up_diff']=olddif
        assert seen==2*n
        q=r['certify'];G=q.__globals__;p0=G['residual_num']
        try:
            G['residual_num']=lambda *x:(R,ns)
            lo,hi,_=q(ex,td,L,U,len(z['op']))
        finally:G['residual_num']=p0
        ref=list(map(F,r['r']['out'][0 if AP else 1]['log_abs_native_Pf']))
        assert lo<=ref[0]<=ref[1]<=hi and hi-lo<F(1,10**9)
    out.append(dict(AP=AP,exact_crosscheck_all_retained_coordinates=True,blocks=blocks,max_input_radius=err,
         tiled_used_verified_component_radius=True,tiled_logpf_interval_width=float(hi-lo),contains_native_CRT=True))

p66=[]
for arg,name,pin in [(3,'U700050','f4dfe913167fb602347fab4a075cc0e635a1828f8ac57e833af2c316688cbe5d'),(4,'U819000-0','dfbc1f758c478ced98739b92e58d440b8faa3d7dae791b76a1ee37e20c551ee8')]:
    raw=np.load(sys.argv[arg],allow_pickle=False); assert raw.shape==(1296,4,4) and raw.dtype==np.float64
    assert hashlib.sha256(np.ascontiguousarray(raw,dtype='<f8').tobytes()).hexdigest()==pin
    row,_,_,p,ix=builder(raw,6,True); keys=[(0,0,0,0),(5,1,0,0),(2,0,0,0)];aa=[]
    for key in keys:
        x=ix[key]; D,paths=row(x);maxe=0.; tests=0
        for code in sorted(paths):
            y=next(iter(paths[code])); R,_=row(y)
            A=cmat(C,D[y]); B=cmat(C,R[x])
            assert all(A[i][j]==neg(B[j][i]) for i in range(12) for j in range(12));tests+=1
        sha=hashlib.sha256()
        for j,b in sorted(D.items()):
            m,u,_,_=directed(b);maxe=max(maxe,float(np.max(u)))
            sha.update(int(j).to_bytes(4,'little')+m.astype('<c16').tobytes()+u.astype('<f8').tobytes())
        aa.append(dict(site=list(key),target_BSR_blocks=len(D),independent_exact_reverse_skew_checks=tests,
            max_input_radius=maxe,center_radius_sha256=sha.hexdigest()))
    p66.append(dict(anchor=name,raw_sha256=pin,selected_rows=aa))
print(json.dumps(dict(status='PASS',exact_normalized_adjoint=True,original_operator='D_s, not C D_s',
    N2=out,N6_partial=p66,N6_full_matrix_allocated=False,N6_factor_run=False,
    ready_as_center_radius_input_primitive=True,whole_N6_source_bound_emitted=False),indent=2))

