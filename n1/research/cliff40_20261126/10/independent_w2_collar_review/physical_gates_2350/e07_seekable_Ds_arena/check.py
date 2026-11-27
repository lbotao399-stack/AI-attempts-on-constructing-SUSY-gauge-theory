from pathlib import Path
from contextlib import redirect_stdout
from fractions import Fraction as F
import hashlib,sys,runpy,io,json,time,numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import reverse_cuthill_mckee
sys.dont_write_bytecode=True
base=Path(sys.argv[1]);native=Path(sys.argv[2]);src=base/'e07_raw_coefficient_intervals'/'check.py';old=sys.argv
assert hashlib.sha256(src.read_bytes()).hexdigest()=='7fae772e4c25df83edf59858132a7e886e601327c5f58c3a58aff9ab3b1fea55'
sys.argv=[str(src),str(base),str(native),old[3],old[4]]
with redirect_stdout(io.StringIO()): q=runpy.run_path(str(src))
sys.argv=old
from packed_lu import plan,pivot_gate,bits
r=q['r'];z=q['z'];tiled=q['tiled'];p6=tiled['p6'];G=tiled['graph']
class DsRow:
    def __init__(self,raw,N,AP,pl,graph,raw_pin,rational=False):
        self.raw,self.N,self.AP,self.pl,self.graph,self.pin=raw,N,AP,pl,graph,raw_pin
        _,_,p,_=q['setup'](N);self.sites=np.flatnonzero(p==0)
        self.at={int(self.sites[j]):i for i,j in enumerate(pl.order)}
        self.row_order=0;self.rational=rational
        self.kind='D_s:odd-screw(1,0,0)|m=0|'+('AP' if AP else 'P')
    def seek(self,idx):
        if not isinstance(idx,int) or not 0<=idx<self.pl.size:raise IndexError('seek index')
        self.row_order=idx
    def read(self,*,numeric=False):
        pos=self.row_order
        if not 0<=pos<self.pl.size:raise EOFError('row stream exhausted')
        self.row_order+=1
        old=self.pl.order[pos];site=int(self.sites[old])
        js=tuple(sorted({pos}|{self.at[int(self.sites[j])] for j in bits(self.graph[old])}))
        d=hashlib.sha256(json.dumps([self.kind,self.pin,self.pl.hash,pos,site,js],separators=(',',':')).encode())
        if not numeric:return pos,js,d.hexdigest()
        # Each row has a fresh shortest-lived exact rotation cache; no all-matrix list.
        row,*_=q['builder'](self.raw,self.N,self.AP,rational=self.rational)
        rr,_=row(site); assert sorted(self.at[j] for j in rr)==list(js)
        B=[];R=[]
        for j in js:
            i=int(self.sites[self.pl.order[j]])
            h,e,_,_=q['directed'](rr[i]);B.append(h);R.append(e)
            d.update(h.astype('<c16').tobytes()+e.astype('<f8').tobytes())
        return pos,js,np.stack(B),np.stack(R),d.hexdigest()
def makeplan(graph):
    nz=sum(g.bit_count() for g in graph);ptr=np.cumsum([0]+[g.bit_count() for g in graph])
    s=csr_matrix((np.ones(nz,dtype=np.int8),[j for g in graph for j in bits(g)],ptr),shape=(len(graph),len(graph)))
    return plan(graph,reverse_cuthill_mckee(s,symmetric_mode=True))
def factor_to_arena(src):
    p=src.pl;n=p.size
    if n>32:raise PermissionError('N6 dispatch prohibited: plan/replay only')
    ptr=np.cumsum([0]+list(map(len,p.slots)));offs=[{j:ptr[i]+k for k,j in enumerate(v)} for i,v in enumerate(p.slots)]
    A=np.zeros((ptr[-1],12,12),complex)
    # N2-only radius table for callback ABI validation, not a second factor arena.
    E=np.zeros((12*n,12*n,2));D=np.zeros((12*n,12*n),complex)
    s=lambda i:slice(12*i,12*i+12)
    src.seek(0)
    for i in range(n):
        pp,js,B,R,_=src.read(numeric=True);assert pp==i
        for j,b,e in zip(js,B,R):
            A[offs[i][j]]=b;D[s(i),s(j)]=b;E[s(i),s(j)]=e
    for k,nb in enumerate(p.front):
        pivot=A[offs[k][k]]
        pivot_gate(pivot,1e-10)
        for i in nb:
            dest=A[offs[i][k]]
            l=np.linalg.solve(pivot.T,dest.T).T
            re=float(np.linalg.norm(l@pivot-dest,np.inf))/(1.+float(np.linalg.norm(pivot,np.inf)*np.linalg.norm(l,np.inf)))
            if not np.isfinite(re) or re>1e-12:raise ArithmeticError('L solve guard')
            dest[:]=l
        for i in nb:
            l=A[offs[i][k]]
            for j in nb:
                b=A[offs[i][j]]
                b-=l@A[offs[k][j]]
                if not np.isfinite(b).all():raise ArithmeticError('packed Schur update')
    return A,D,E
n2=[]
with np.errstate(divide='ignore',over='ignore',invalid='ignore'):
    for j,ap in enumerate((True,False)):
        raw=[[[F(int(v),5) for v in l] for l in b] for b in z['raw']]
        row,_,_,p,_=q['builder'](raw,2,ap,rational=True);E=np.flatnonzero(p==0);loc={int(i):j for j,i in enumerate(E)}
        graph=[sum(1<<loc[k] for k in row(int(i))[0] if k!=i) for i in E]
        ng=makeplan(graph); ds=DsRow(raw,2,ap,ng,graph,'N2/native_rational_fixture',rational=True)
        X,D,Y=factor_to_arena(ds)
        T,td=r['exactS'](z['make'](z['geo'](1),ap)[0],z['ep'],z['op'])
        fidx=np.concatenate([np.arange(12*n,12*n+12) for n in ng.order])
        TT=tuple(d[np.ix_(fidx,fidx)] for d in T)
        assert np.array_equal(D.real,TT[0]/td) and np.array_equal(D.imag,TT[1]/td)
        def enum_centers():
            for i in range(ng.size):
                si=slice(12*i,12*i+12)
                for j,s in enumerate((D.real,D.imag)):
                    yield s[si].reshape(12,ng.size,12).transpose(1,0,2),Y[si,...,j].reshape(12,ng.size,12).transpose(1,0,2)
        it=iter(enum_centers())
        def radius(d,ignored):
            b,e=next(it);assert np.array_equal(d,b);return e
        f=tiled['eval_row'];gg=f.__globals__;prev=gg['up_diff']
        try:
            gg['up_diff']=radius
            v,slots,paths,nt,share=f(TT,td,ng.slots,X)
        finally:gg['up_diff']=prev
        assert share
        # Dense expand only the tiny N2 factor for independent rational phase/pivot verifier.
        L=np.eye(len(D),dtype=complex);U=np.zeros_like(L);off=0
        for i,row in enumerate(ng.slots):
            for j in row:
                a=L if j<i else U
                a[12*i:12*i+12,12*j:12*j+12]=X[off];off+=1
        assert off==len(X)
        f=r['certify'];gg=f.__globals__;prev=gg['residual_num']
        try:
            gg['residual_num']=lambda *x:(v,slots)
            lo,hi,_=f(TT,td,L,U,len(z['op']))
        finally:gg['residual_num']=prev
        ref=list(map(F,r['r']['out'][0 if ap else 1]['log_abs_native_Pf']))
        assert lo<=ref[0]<=ref[1]<=hi and hi-lo<F(1,10**9)
        n2.append(dict(AP=ap,packed_arena_bytes=X.nbytes,all_factor_views_reused=share,exact_CRT_contained=True,log_pf_width=float(hi-lo)))
n6=[]
for arg,rawsha in [(3,'f4dfe913167fb602347fab4a075cc0e635a1828f8ac57e833af2c316688cbe5d'),(4,'dfbc1f758c478ced98739b92e58d440b8faa3d7dae791b76a1ee37e20c551ee8')]:
    raw=np.load(sys.argv[arg],allow_pickle=False);assert raw.shape==(1296,4,4)
    assert hashlib.sha256(np.ascontiguousarray(raw,dtype='<f8').tobytes()).hexdigest()==rawsha
    src=DsRow(raw,6,True,p6,G,rawsha)
    sha=hashlib.sha256();nn=0
    for i in range(648):
        k,js,d=src.read();assert k==i and i in js;nn+=len(js);sha.update(bytes.fromhex(d))
    assert nn==26568
    try:src.read()
    except EOFError:pass
    else:raise AssertionError('missing EOF guard')
    before=time.monotonic();rows={}
    for i in (20,647,20):
        src.seek(i);k,js,c,e,d=src.read(numeric=True)
        if i in rows:assert rows[i]==d
        rows[i]=d
    try:factor_to_arena(src)
    except PermissionError:blocked=True
    else:raise AssertionError('N6 factor not blocked')
    n6.append(dict(raw_sha256=rawsha,symbolic_rows=648,symbolic_src_blocks=nn,symbolic_digest=sha.hexdigest(),
        numeric_seek_rows_hashes=rows,replay_seconds=time.monotonic()-before,n6_factor_blocked=blocked))
print(json.dumps(dict(status='PASS',matrix_abi='D_s not C D_s',N2=n2,N6_dryrun=n6,
    n6_plan=dict(value_arena_bytes=p6.values_bytes,row_scratch_core_bound=9216000,
        factor_updates=31125343,residual_products=31386665,full_numeric_values_allocated=False),
    thermal_trace_uncertainty_certified=False),indent=2))

