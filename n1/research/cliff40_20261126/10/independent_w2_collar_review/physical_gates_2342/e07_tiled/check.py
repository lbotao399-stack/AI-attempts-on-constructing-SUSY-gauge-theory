from pathlib import Path
from fractions import Fraction as F
from contextlib import redirect_stdout
from scipy.sparse.csgraph import reverse_cuthill_mckee
import sys,runpy,io,hashlib,json,time,numpy as np
sys.dont_write_bytecode=True
base=Path(sys.argv[1]);native=Path(sys.argv[2]);s=base/'e07_hilo_blas_residual'/'check.py'
assert hashlib.sha256(s.read_bytes()).hexdigest()=='367bd9dfab3f32c74065fbfbf37bd108a9e1e47443371d347c7d447aaa292fa0'
saved=sys.argv;sys.argv=[str(s),str(base),str(native)]
with redirect_stdout(io.StringIO()): data=runpy.run_path(str(s))
sys.argv=saved
assert hashlib.sha256((base/'e07_packed_site_lu'/'packed_lu.py').read_bytes()).hexdigest()=='a7926047f7a616b0cecf922015d55ccc8b9904c891cbebdfddb27eb7a2594735'
sys.path.insert(0,str(base/'e07_packed_site_lu'))
from packed_lu import plan
h=data['h'];r=data['r'];z=data['z'];ln=r['ln'];dec=r['dec']
graph=h['G'];p6=plan(graph,reverse_cuthill_mckee(h['sym']['S'],symmetric_mode=True))
assert p6.hash=='ff48d631e3463e0d01b14c00e7af285b7b0e533ca732b8c3b0175c108fa68333'
u6=[tuple(x for x in s if x>=i) for i,s in enumerate(p6.slots)]
jc=[{j for k in ss if k<=i for j in u6[k]} for i,ss in enumerate(p6.slots)]
R6=sum(len(u6[k]) for i,ss in enumerate(p6.slots) for k in ss if k<=i)
assert R6==31386665
tile=16
TILES6=sum((len(u6[k])+tile-1)//tile for i,ss in enumerate(p6.slots) for k in ss if k<=i)
def up_f(a):
    return float(np.nextafter(float(a),np.inf)) if a else 0.
def upward(a):
    a=np.asarray(a)
    assert np.all(a>=0) and np.isfinite(a).all()
    return np.where(a==0,0,np.nextafter(a,np.inf))
def add(a,b):return upward(a+b)
def mul(a,b):return upward(a*b)
def split_many(X):
    assert X.ndim==3
    data['a']['checked'](X)
    w=np.max(abs(X),axis=(1,2),keepdims=True)
    scale=np.ldexp(np.ones_like(w),np.frexp(w)[1]-23)
    scale=np.where(w==0,1,scale)
    k=np.rint(X/scale); H=k*scale; L=X-H
    assert np.max(abs(k))<=2**23
    sel=H!=0
    assert np.all(abs(H[sel])<=2*abs(X[sel])) and np.all(abs(X[sel])<=2*abs(H[sel]))
    return H,L
def up_diff(a,b):
    out=np.empty(a.shape)
    for ij,x in np.ndenumerate(a):out[ij]=up_f(abs(F(float(x))-b[ij]))
    return out
def pack(L,U):
    n=len(L)//12;row=[];are=[]
    for i in range(n):
        v={}
        for j in range(n):
            A=(L if j<i else U)[12*i:12*i+12,12*j:12*j+12]
            if np.any(A):v[j]=A
        assert i in v
        row.append(tuple(v));are.extend(v.values())
    # Pilot packs its generated L/U ONCE; future factor must write directly to this same packed layout.
    return row,np.array(are,dtype=complex)
def eval_row(T,td,rows,arena):
    n=len(rows); ptr=np.cumsum([0]+list(map(len,rows))); off=[{j:ptr[i]+k for k,j in enumerate(js)} for i,js in enumerate(rows)]
    width=F(0);paths=batches=0;reuse=True
    g24=up_f(F(24,(1<<53)-24))
    for i in range(n):
        ix=slice(12*i,12*i+12)
        rd=[(a[ix].reshape(12,n,12).transpose(1,0,2)/td).copy() for a in T]
        Q=[[d.copy(),np.zeros_like(d),np.zeros_like(d)] for d in rd]
        err=[np.zeros((n,1,1)),np.zeros((n,1,1))]
        num=np.zeros(n,dtype=np.int32)
        for k in rows[i]:
            if k>i:break
            L=(np.eye(12,dtype=complex) if k==i else arena[off[i][k]])
            if k<i:reuse &= np.shares_memory(L,arena)
            spl=[split_many(u[None]) for u in (L.real,L.imag)]
            jlist=rows[k]
            q0=jlist.index(k)
            for a in range(q0,len(jlist),tile):
                b=min(a+tile,len(jlist)); jj=jlist[a:b]
                U=arena[ptr[k]+a:ptr[k]+b];reuse &= np.shares_memory(U,arena)
                paths+=len(U);batches+=1
                us=[split_many(u) for u in (U.real,U.imag)]
                for si,ti,c,sg in ((0,0,0,-1),(1,1,0,1),(0,1,1,-1),(1,0,1,-1)):
                    for ha,A in enumerate(spl[si]):
                        for hb,B in enumerate(us[ti]):
                            C=A@B
                            if sg<0:C=-C
                            if ha or hb:
                                # Per-block nonnegative maximal product envelope, outward at every operation.
                                e=mul(mul(12.,g24),
                                      mul(np.max(abs(A)),np.max(abs(B),axis=(1,2),keepdims=True)))
                            for d,j in enumerate(jj):
                                x,y,Z=(q[j] for q in Q[c])
                                s0=x+C[d]; zz=s0-x; low=(x-(s0-zz))+(C[d]-zz)
                                x[:]=s0; y+=low; Z+=abs(low)
                                if ha or hb:err[c][j]=add(err[c][j],e[d])
                num[list(jj)]+=8 # eight rounded constituent terms per real coordinate per block path.
        bound=np.zeros(12)
        gu=np.array([up_f(F(int(k),(1<<53)-int(k))) for k in num])[:,None,None]
        dn=np.nextafter(1-gu,-np.inf)
        for s0,d in enumerate(rd):
            kh,kl,E=Q[s0]
            assert all(np.isfinite(a).all() for a in (kh,kl,E))
            mag=upward(abs(kh+kl));corr=upward(mul(gu,E)/dn)
            dx=T[s0][ix].reshape(12,n,12).transpose(1,0,2)
            exact=np.empty(dx.shape,dtype=object)
            for ij,y in np.ndenumerate(dx):exact[ij]=F(int(y),td)
            total=add(add(mag,corr),add(up_diff(d,exact),err[s0]))
            for j in range(n):
                for col in range(12):bound=add(bound,total[j,:,col])
        width=max(width,F(float(np.max(bound))))
    return width,n*n,paths,batches,bool(reuse)
out=[]
with np.errstate(divide='ignore',over='ignore',invalid='ignore'):
    for j,AP in enumerate((True,False)):
        D,A=z['make'](z['geo'](1),AP);e,o=z['ep'],z['op']
        T,td=r['exactS'](D,e,o);v=np.repeat((-1,0,1,1,0,-1,1,0),12)
        TT=tuple(x*(1<<(v[:,None]+v[None,:]+2)) for x in T);tt=td*4
        L,U=r['blocklu']((TT[0]+1j*TT[1])/tt);rows,arena=pack(L,U)
        exact,_=r['residual_num'](TT,tt,L,U)
        start=time.perf_counter();R,slots,np0,nb,views=eval_row(TT,tt,rows,arena);dur=time.perf_counter()-start
        assert views and exact<=R<3*exact and np0==204
        f=r['certify'];gg=f.__globals__;old=gg['residual_num']
        try:
            gg['residual_num']=lambda *x:(R,slots)
            lo,hi,_=f(TT,tt,L,U,len(o))
        finally:gg['residual_num']=old
        dl,dh=ln(F(2));lo-=12*dh;hi-=12*dl
        ref=list(map(F,r['r']['out'][j]['log_abs_native_Pf']))
        assert lo<=ref[0]<=ref[1]<=hi and hi-lo<F(1,10**9)
        out.append(dict(AP=AP,tiled_residual_upper=float(R),exact_residual_upper=float(exact),CRT_contained=True,
            log_pf_width=float(hi-lo),BLAS_output_tile_groups=nb,all_factor_panels_share_arena=views,fixture_seconds=dur))
print(json.dumps(dict(status='PASS',N2=out,N6_PLAN_ONLY=dict(sites=p6.size,expected_factor_bytes=p6.values_bytes,
    total_block_products=R6,joined_U_row_tiles=TILES6,max_U_row_blocks=max(map(len,u6)),
    max_unique_residual_columns=max(map(len,jc)),tile=tile,
    reusable_core_row_scratch_bound_bytes=12*12*p6.size*8*12+16*12*12*8*14,
    N6_factor_allocated=False,N6_factor_run=False),thermal_trace_error_certified=False),indent=2))
