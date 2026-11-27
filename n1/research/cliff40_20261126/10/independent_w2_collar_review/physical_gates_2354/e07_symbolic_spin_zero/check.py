from pathlib import Path
from contextlib import redirect_stdout
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import reverse_cuthill_mckee
import sys,runpy,io,json,hashlib,time,numpy as np
sys.dont_write_bytecode=True
base=Path(sys.argv[1]);native=Path(sys.argv[2]);src=base/'e07_sparse_residual_gate'/'check.py';old=sys.argv
assert hashlib.sha256(src.read_bytes()).hexdigest()=='f090a2647cd8ece2e8400e0d2002638eb46bec7520ff8f5beae28fa725a6311b'
sys.argv=[str(src),str(native),str(base/'e07_outward_native_logpf'/'check.py'),str(base/'e07_odd_screw_full_pf'/'check.py')]
with redirect_stdout(io.StringIO()):q=runpy.run_path(str(src))
sys.argv=old
z=q['z'];from wilson_gauge import geometry
from ward_sample import PROJECTORS
assert hashlib.sha256((base/'e07_packed_site_lu'/'packed_lu.py').read_bytes()).hexdigest()=='a7926047f7a616b0cecf922015d55ccc8b9904c891cbebdfddb27eb7a2594735'
sys.path.insert(0,str(base/'e07_packed_site_lu'))
from packed_lu import plan,bits
from itertools import product
codes=np.arange(1<<16,dtype=np.uint16)
# Table OR selected output bits by source-row bit mask, uint16 packed guard.
T=np.zeros((1<<16,16),dtype=np.uint16)
for a in range(16):
    for k in range(4):
        if a>>k&1:T[:,a]|=(codes>>(4*k))&15
rs=np.zeros(1<<16,dtype=np.uint8);cs=rs.copy()
for j in range(4):
    sl=((codes>>(4*j))&15).astype(np.uint8)
    rs|=((sl!=0).astype(np.uint8)<<j);cs|=sl
def mm(a,b):
    return T[b,a&15] | (T[b,(a>>4)&15]<<4) | (T[b,(a>>8)&15]<<8) | (T[b,a>>12]<<12)
def pair(ar,ai,br,bi):return mm(ar,br)|mm(ai,bi),mm(ar,bi)|mm(ai,br)
def mask(x):return sum(1<<(i*4+j) for i,j in product(range(4),repeat=2) if x[i,j]!=0)
def invgraph(r,i):
    # Inverse reachability of real embedding [R,-I;I,R]; reflexive closure.
    g=[]
    for u in range(4):
        x=(int(r)>>(4*u))&15;y=(int(i)>>(4*u))&15
        g.append(x|(y<<4)|(1<<u))
    for u in range(4):
        x=(int(r)>>(4*u))&15;y=(int(i)>>(4*u))&15
        g.append(y|(x<<4)|(1<<(u+4)))
    for k in range(8):
        for s in range(8):
            if g[s]>>k&1:g[s]|=g[k]
    return np.uint16(sum((g[j]&15)<<(4*j) for j in range(4))),np.uint16(sum((g[j]>>4)<<(4*j) for j in range(4)))
def native(N):
    x,fw,bw=geometry(N);ix={tuple(t):i for i,t in enumerate(x.tolist())}
    for j,(t,a,b,c) in enumerate(x.tolist()):
        if t==N-1:fw[j,0]=ix[(0,(a+1)%N,b,c)]
        if t==0:bw[j,0]=ix[(N-1,(a-1)%N,b,c)]
    w=np.asarray([a[:,i] for i in range(4) for a in (fw,bw)])
    par=x.sum(axis=1)%2; E=np.flatnonzero(par==0); idx={int(x):i for i,x in enumerate(E)}
    P={}
    for l in (1,2,3):
        for d in product(range(8),repeat=l):
            B=np.eye(4,dtype=complex)
            for i in d:B=np.einsum('ik,kj->ij',B,PROJECTORS[i],optimize=False)
            rr,ii=mask(B.real),mask(B.imag)
            if rr|ii:P[d]=rr,ii
    R=np.zeros((len(E),len(E)),dtype=np.uint16); I=R.copy()
    for i,s in enumerate(E):
        R[i,i]|=np.uint16(0x8421)
        for d,(r,q) in P.items():
            a=s; pp=[]
            for j in d:a=w[j,a];pp.append(par[a])
            if pp!=[1]*(len(d)-1)+[0]:continue
            R[i,idx[int(a)]]|=np.uint16(r);I[i,idx[int(a)]]|=np.uint16(q)
    S=(R|I)!=0;np.fill_diagonal(S,False);assert np.array_equal(S,S.T)
    g=[sum(1<<int(j) for j in np.flatnonzero(row)) for row in S]
    pl=plan(g,reverse_cuthill_mckee(csr_matrix(S),symmetric_mode=True))
    o=np.array(pl.order);return R[np.ix_(o,o)],I[np.ix_(o,o)],pl
def evolve(R,I,p):
    n=len(R);count=np.zeros(4,dtype=np.int64);bc=0
    for k,ns in enumerate(p.front):
        f=np.array(ns,dtype=int)
        if len(f):
            ir,ii=invgraph(R[k,k],I[k,k])
            R[f,k],I[f,k]=pair(R[f,k].copy(),I[f,k].copy(),ir,ii)
            a,b=R[f,k,None],I[f,k,None]
            c,d=R[k,None,f].reshape(1,-1),I[k,None,f].reshape(1,-1)
            g,h=pair(a,b,c,d)
            k2=np.ix_(f,f)
            R[k2]|=g;I[k2]|=h
        earlier=np.array((k,)+ns,dtype=int)
        p0=R[earlier,k].copy();p0[0]=0x8421
        p1=I[earlier,k].copy();p1[0]=0
        v0,v1=R[k,earlier],I[k,earlier]
        for e,(x,y) in enumerate(((p0,v0),(p1,v1),(p0,v1),(p1,v0))):
            count[e]+=np.count_nonzero(~((cs[x][:,None]&rs[y][None,:])!=0))
        bc+=len(earlier)**2
    return count,bc
def actual_overlap(A,M):
    n=len(M);forbidden=0.
    for i in range(n):
        for j in range(n):
            h=int(M[i,j])
            for s,t in product(range(4),repeat=2):
                if not(h>>(4*s+t)&1):forbidden=max(forbidden,float(np.max(abs(A[12*i+3*s:12*i+3*s+3,12*j+3*t:12*j+3*t+3]))))
    return forbidden
n2=[]
with np.errstate(divide='ignore',over='ignore',invalid='ignore'):
    R,I,p=native(2)
    n=p.size;o=np.concatenate([np.arange(12*j,12*j+12) for j in p.order])
    Rx,Ix=R.copy(),I.copy();c,b=evolve(Rx,Ix,p)
    for AP in (True,False):
        D,A=z['make'](z['geo'](1),AP);T0,td=q['exactS'](D,z['ep'],z['op'])
        a,b0=(m[np.ix_(o,o)] for m in T0)
        assert actual_overlap(a,R)==0 and actual_overlap(b0,I)==0
        L,U=q['blocklu']((a+1j*b0)/td)
        E=L+U-np.eye(len(L))
        err=max(actual_overlap(E.real,Rx),actual_overlap(E.imag,Ix))
        assert err==0
        n2.append(dict(AP=AP,forbidden_factor_max=err,any_skips_int_masks=c.tolist()))
R,I,p=native(6)
assert p.hash=='ff48d631e3463e0d01b14c00e7af285b7b0e533ca732b8c3b0175c108fa68333'
t=time.perf_counter();c,b=evolve(R,I,p);dt=time.perf_counter()-t
assert b==31386665
maskhash=hashlib.sha256(R.astype('<u2').tobytes()+I.astype('<u2').tobytes()).hexdigest()
print(json.dumps(dict(status='PASS',orig_N2=n2,N6_SYMBOLIC_ONLY=dict(
  trace_matrix_size=p.size,residual_block_products=b,skip_real_pairs_rr_ii_ri_ir=c.tolist(),
  guaranteed_constituent_gemm_savings=int(c.sum())*4,total_remaining_constituent_gemm_bound=(4*b-int(c.sum()))*4,
  mask_sha256=maskhash,elapsed_symbolic_s=dt,symbolic_masks_core_bytes=R.nbytes+I.nbytes,
  actual_numeric_factor_run=False),Pf_orientation_not_derived_from_masks=True),indent=2))

