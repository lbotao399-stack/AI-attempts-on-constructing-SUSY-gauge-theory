from pathlib import Path
from itertools import product,combinations
import sys,hashlib,json,time,resource,numpy as np
sys.dont_write_bytecode=True
p=Path(sys.argv[1])
for n,s in [('ward_sample.py','888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'),('wilson_gauge.py','fabb8375936d438db9a049852797ba37261e5b5bb55451ccdc4399c04bb8dc9e')]:
    assert hashlib.sha256((p/n).read_bytes()).hexdigest()==s
sys.path.insert(0,str(p));from ward_sample import GAMMA,PROJECTORS,shifts,hop
from wilson_gauge import geometry
N=6;V=N**4;x,f,b=geometry(N);lookup={tuple(r):i for i,r in enumerate(x.tolist())};delta=(1,0,0)
for n,(t,*r) in enumerate(x.tolist()):
    if t==5:f[n,0]=lookup[(0,)+tuple((r[j]+delta[j])%N for j in range(3))]
    if t==0:b[n,0]=lookup[(5,)+tuple((r[j]-delta[j])%N for j in range(3))]
assert all(np.array_equal(b[f[:,j],j],np.arange(V)) for j in range(4))
assert all(np.array_equal(f[f[:,i],j],f[f[:,j],i]) for i,j in combinations(range(4),2))
g=x,f,b
walk=np.asarray([a[:,i] for i in range(4) for a in (f,b)])
par=x.sum(axis=1)%2; E=np.flatnonzero(par==0);O=np.flatnonzero(par==1);label=np.full(V,-1,dtype=int);label[E]=np.arange(len(E))
same=[(i,int(walk[0,i])) for i in range(V) if par[i]==par[walk[0,i]]]
assert len(same)==216 and len({i for a,b in same for i in (a,b)})==432
assert sum(par[i]==0 for i,_ in same)==108
C=GAMMA[0]@GAMMA[2]
C12=np.kron(C,np.eye(3))
spin={}
for l in (1,2,3):
    for path in product(range(8),repeat=l):
        z=C.copy()
        for i in path:z=z@PROJECTORS[i]
        if np.any(z):spin[path]=-z/4**(l-1)
codes=[];groups=[];counts=[0,0,0];eventset=set()
for e in E:
    paths=[]
    for i in range(8):
        b0=int(walk[i,e])
        if par[b0]==0:
            paths.append((b0,(i,),(int(e),)))
            continue
        for j in range(8):
            b1=int(walk[j,b0])
            if par[b1]==0:
                paths.append((b1,(i,j),(int(e),b0)))
                continue
            for k in range(8):
                b2=int(walk[k,b1])
                if par[b2]==0:paths.append((b2,(i,j,k),(int(e),b0,b1)))
    r={int(label[e]):[]}
    for dest,key,sx in paths:
        if key not in spin:continue
        assert label[dest]>=0
        counts[len(key)-1]+=1; eventset.add((int(e),dest,key))
        r.setdefault(int(label[dest]),[]).append((key,sx))
    groups.append(sorted(r.items()))
assert counts[0]==216 and counts[2]>0
for src,dst,key in eventset:
    rv=tuple(i^1 for i in key[::-1])
    assert (dst,src,rv) in eventset and np.array_equal(spin[key],-spin[rv].T)
indptr=np.cumsum([0]+[len(r) for r in groups]).astype(np.int32)
indices=np.array([j for r in groups for j,_ in r],dtype=np.int32)
assert np.all(np.diff(indptr)>0)
def matvec(A,v):
    w=np.empty_like(v)
    for i in range(len(E)):
        j,k=indptr[i:i+2]
        w[i]=np.einsum('pij,pj->i',A[j:k],v[indices[j:k]],optimize=False)
    return w
def assembly(rot):
    A=np.empty((len(indices),12,12),np.complex128)
    for i,row in enumerate(groups):
        z=indptr[i]
        for n,(j,ps) in enumerate(row):
            buf=A[z+n];buf[:]=4*C12 if i==j else 0
            for key,sx in ps:
                R=rot[key[0],sx[0]]
                for m in range(1,len(key)):R=R@rot[key[m],sx[m]]
                buf+=np.kron(spin[key],R)
    return A
def ref(rot,vec):
    # Independent original full native hop path; no preassembled reduced blocks.
    y=np.zeros((V,4,3,1),complex); y[E]=vec.reshape(-1,4,3,1)
    First=hop(y,walk,rot)
    o=np.zeros_like(y);o[O]=First[O]/4
    d=hop(o,walk,rot);o[O]-=d[O]/4
    od=hop(o,walk,rot)
    val=(4*y[E]+First[E]-od[E]).reshape(-1,12)
    return np.einsum('ij,xj->xi',C12,val,optimize=False)
out=[]
for name,sha,arg in [('U700050','f4dfe913167fb602347fab4a075cc0e635a1828f8ac57e833af2c316688cbe5d',2),
                     ('U819000-0','dfbc1f758c478ced98739b92e58d440b8faa3d7dae791b76a1ee37e20c551ee8',3)]:
    u=np.load(sys.argv[arg],allow_pickle=False)
    assert u.shape==(1296,4,4) and u.dtype==np.float64 and np.isfinite(u).all()
    assert hashlib.sha256(np.ascontiguousarray(u,dtype='<f8').tobytes()).hexdigest()==sha
    u=u/np.linalg.norm(u,axis=-1,keepdims=True)
    w,r=shifts(u,g);assert np.array_equal(w,walk)
    for i in range(8):
        assert np.array_equal(r[i],r[i^1,walk[i]].transpose(0,2,1))
    t=time.monotonic(); A=assembly(r); dt=time.monotonic()-t
    nz=int(np.count_nonzero(np.max(abs(A),axis=(1,2))>0))
    skew=0.
    for i in range(len(E)):
        for n in range(indptr[i],indptr[i+1]):
            j=indices[n];l,h=indptr[j:j+2]; k=l+np.searchsorted(indices[l:h],i)
            assert k<h and indices[k]==i
            skew=max(skew,float(np.max(abs(A[n]+A[k].T))))
    a=np.arange(len(E)*12).reshape(-1,12)
    v=(a%23 -11)/23 +1j*(a%19-9)/19
    got=matvec(A,v); expected=ref(r,v)
    err=float(np.max(abs(got-expected)))
    assert skew<2e-14 and err<5e-14
    out.append(dict(anchor=name,raw_sha256=sha,assembly_seconds=dt,nonzero_blocks_float_exact=nz,skew_error=skew,
        native_matrixfree_schur_abs_error=err,bsr_bytes=A.nbytes+indices.nbytes+indptr.nbytes))
    del A
print(json.dumps(dict(status='PASS',N=6,twist=list(delta),boundary='AP',m=0,block_shape=[len(E),len(E),12,12],
    scalar_shape=[12*len(E),12*len(E)],structural_blocks=len(indices),paths_1_2_3=counts,
    exact_symbolic_reversal=True,preflight_assembly=True,dense_factor_run=False,
    peak_process_RSS_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,anchors=out),indent=2))
