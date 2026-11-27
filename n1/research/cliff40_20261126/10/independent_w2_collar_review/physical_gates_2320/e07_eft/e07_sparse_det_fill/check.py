from pathlib import Path
from itertools import product
from math import log
from scipy.sparse import csr_matrix,csc_matrix
from scipy.sparse.csgraph import reverse_cuthill_mckee
from scipy.sparse.linalg import splu
from contextlib import redirect_stdout
import runpy,io,sys,json,hashlib,numpy as np
sys.dont_write_bytecode=True
native=Path(sys.argv[1]); n2=Path(sys.argv[2])
assert hashlib.sha256((native/'ward_sample.py').read_bytes()).hexdigest()=='888cec547a95f981cd3a5c0354cffbf869ae9494aabff84e66dbe8b682046a5d'
assert hashlib.sha256(n2.read_bytes()).hexdigest()=='e9bb456f9ab684981ae044c011642a5036260651332a1c30c90b60a58330b526'
orig=sys.argv;sys.argv=[str(n2),str(native)]
with redirect_stdout(io.StringIO()): z=runpy.run_path(str(n2))
sys.argv=orig
from ward_sample import GAMMA,PROJECTORS
from wilson_gauge import geometry
def elem(A,order):
    # Tiny N2 implementation: only fixed site pivots, no site row swaps.
    n=len(A)//12
    p=np.concatenate([np.arange(12*i,12*i+12) for i in order])
    M=A[np.ix_(p,p)].copy()
    s=0.;phi=1.+0j;minacc=float('inf')
    for i in range(n):
        k=12*i;j=k+12
        D=M[k:j,k:j]
        mine=float(np.linalg.eigvalsh((D+D.conj().T)/2)[0])
        minacc=min(minacc,mine);assert mine>0
        a,b=np.linalg.slogdet(D);s+=b;phi*=a
        if j<len(M):M[j:,j:]-=M[j:,k:j]@np.linalg.solve(D,M[k:j,j:])
    return s,phi,minacc
n2out=[]
# Mac BLAS status flags may be spurious; explicitly verify finite outputs.
with np.errstate(divide='ignore',over='ignore',invalid='ignore'):
    for ap in (True,False):
        D,A=z['make'](z['geo'](1),ap);e,o=z['ep'],z['op'];C=z['Cb']
        No=D[np.ix_(o,o)]-4*np.eye(len(o));assert np.array_equal(No@No,np.zeros_like(No))
        S=D[np.ix_(e,e)]-D[np.ix_(e,o)]@(.25*np.eye(len(o))-.0625*No)@D[np.ix_(o,e)]
        # Sparse LU conventional sanity only; exact orientation separately established by direct test.
        aux=splu(csc_matrix(S),permc_spec='COLAMD')
        lg=float(np.log(abs(aux.U.diagonal())).sum())
        fixed,phase,mine=elem(S,range(len(e)//12))
        sign,ref=z['pf_float'](A)
        candidate=(len(o)*log(4)+lg)/2
        assert abs(candidate-ref)<1e-10 and abs(fixed-lg)<1e-10 and abs(phase-1)<1e-12
        assert np.isfinite([candidate,lg,fixed,mine]).all() and sign==1
        n2out.append(dict(AP=ap,orient_from_nonparallel_W=sign,log_pf_sparse=candidate,
            direct_skew_log_error=abs(candidate-ref),fixed_site_pivot_logdet_error=abs(fixed-lg),
            min_pivot_accretivity_engineering=mine,sparse_scipy_numeric_LU_nnz=int(aux.L.nnz+aux.U.nnz)))
def native_graph():
    N=6; x,f,b=geometry(N); lut={tuple(v):i for i,v in enumerate(x.tolist())}
    for i,(t,*r) in enumerate(x.tolist()):
        if t==5:f[i,0]=lut[(0,(r[0]+1)%N,r[1],r[2])]
        if t==0:b[i,0]=lut[(5,(r[0]-1)%N,r[1],r[2])]
    w=np.asarray([a[:,i] for i in range(4) for a in (f,b)])
    par=x.sum(axis=1)%2; ev=np.flatnonzero(par==0); labels={int(s):j for j,s in enumerate(ev)}
    C=GAMMA[0]@GAMMA[2]
    support=set()
    for l in (1,2,3):
        for d in product(range(8),repeat=l):
            p=C.copy()
            for i in d:p=p@PROJECTORS[i]
            if np.any(p):support.add(d)
    g=[0]*len(ev)
    for l,s in enumerate(ev):
        dest=set()
        for d in support:
            t=s;bpath=[]
            for i in d:t=w[i,t];bpath.append(par[t])
            if bpath==[1]*(len(d)-1)+[0]:dest.add(labels[int(t)])
        for j in dest:
            if j!=l:g[l]|=1<<j
    for i,u in enumerate(g):
        for j in bits(u):assert g[j]>>i&1
    return g
def bits(a):
    while a:
        j=(a&-a).bit_length()-1;yield j;a^=1<<j
G=native_graph();n=len(G)
assert n+sum(u.bit_count() for u in G)==26568
S=csr_matrix((np.ones(sum(u.bit_count() for u in G),dtype=np.int8),
              [j for i,u in enumerate(G) for j in bits(u)],np.cumsum([0]+[u.bit_count() for u in G])),shape=(n,n))
def fill(order=None):
    g=G.copy(); alive=(1<<n)-1
    edges=0;maximum=0;peak=0;updates=0;oh=[]
    for k in range(n):
        i=min(bits(alive),key=lambda j:((g[j]&alive).bit_count(),j)) if order is None else int(order[k])
        nb=g[i]&alive;d=nb.bit_count()
        assert alive>>i&1 and not nb>>i&1
        alive^=1<<i;maximum=max(maximum,d);edges+=d;updates+=d*d;oh.append(i)
        for j in bits(nb):g[j]=(g[j]|nb)&~((1<<i)|(1<<j))
        peak=max(peak,(n-k-1)+sum((g[j]&alive).bit_count() for j in bits(alive)))
    sha=hashlib.sha256(np.asarray(oh,dtype='<i4').tobytes()).hexdigest()
    return dict(symmetric_LU_slot_blocks=n+2*edges,initial_blocks=26568,
        byte_bound_value_storage=(n+2*edges)*12*12*16,max_active_schur_value_bytes=max(peak,26568)*12*12*16,
        max_front_blocks=maximum+1,block_GEMM_update_count=updates,naive_complex_multiply_adds=updates*12**3,order_sha256=sha)
r=dict(natural=fill(list(range(n))),RCM=fill(reverse_cuthill_mckee(S,symmetric_mode=True)),greedy_min_degree=fill())
print(json.dumps(dict(status='PASS',native_N6_sites=n,native_N6_dense_factor_run=False,
    N2_AP_P_calibration=n2out,N6_exact_symbolic_fixed_order=r,orientation='m0 W positive, no determinant sign recovery'),indent=2))
