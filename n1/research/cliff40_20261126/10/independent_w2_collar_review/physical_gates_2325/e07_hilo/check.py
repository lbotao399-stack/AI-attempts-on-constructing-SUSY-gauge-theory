from pathlib import Path
from fractions import Fraction as F
from contextlib import redirect_stdout
import hashlib,sys,runpy,io,json,time,numpy as np
sys.dont_write_bytecode=True
base=Path(sys.argv[1]);native=Path(sys.argv[2]);src=base/'e07_eft_residual'/'check.py'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='1b080ce1f4f812541aad00364cffea1491a5f9182e55480b9b5eb889e594b0b9'
bak=sys.argv;sys.argv=[str(src),str(base),str(native)]
with redirect_stdout(io.StringIO()):a=runpy.run_path(str(src))
sys.argv=bak
h=a['h'];r=h['r'];z=h['z'];ln=r['ln'];dec=r['dec']
def guarded_part(X):
    cm=sum(int(c)<<k for k,c in enumerate(np.any(X!=0,axis=0)))
    rm=sum(int(c)<<k for k,c in enumerate(np.any(X!=0,axis=1)))
    return X,F(float(np.max(abs(X)))),cm,rm
def split(X):
    a['checked'](X); w=float(np.max(abs(X)))
    if not w:return guarded_part(X),guarded_part(X)
    e=int(np.frexp(w)[1])-23
    scale=float(2.**e)
    K=np.rint(X/scale)
    assert np.max(abs(K))<=2**23
    H=K*scale;L=X-H
    sel=H!=0
    assert np.all(H[sel]*X[sel]>0) and np.all(abs(H[sel])<=2*abs(X[sel])) and np.all(abs(X[sel])<=2*abs(H[sel]))
    return guarded_part(H),guarded_part(L)
G24=F(24,(1<<53)-24)
def pair(A,B):
    terms=[];err=F(0);skip=0
    for ia,(a,amax,ac,_) in enumerate(A):
        for ib,(b,bmax,_,br) in enumerate(B):
            if not(ac&br):skip+=1;continue
            v=a@b
            assert np.isfinite(v).all()
            terms.append(v)
            if ia or ib:err+=12*G24*amax*bmax
    return terms,err,skip
def resid(T,td,L,U):
    n=len(L)//12;src={};dst={};paths=nonzerop=omitted=0;out=F(0);slots=0
    s=lambda i:slice(12*i,12*i+12)
    for i in range(n):
        for j in range(n):
            for data,P in ((L,src),(U,dst)):
                v=data[s(i),s(j)]
                if np.any(v):P[i,j]=(split(v.real),split(v.imag))
    def sum_into(state,b,sign):
        s,t,k=state
        if sign==-1:b=-b
        z=s+b; w=z-s
        low=(s-(z-w))+(b-w)
        return z,t+low,k+abs(low)
    for i in range(n):
        rows=[F(0)]*12
        for j in range(n):
            ex,ey=(m[s(i),s(j)] for m in T);dr=ex/td;di=ey/td
            q=[a['init'](dr),a['init'](di)];err=[F(0),F(0)];kapp=[0,0]
            for k in range(n):
                if (i,k) not in src or (k,j) not in dst:continue
                paths+=1;X=src[i,k];Y=dst[k,j]
                for h0,h1,t,sgn in ((0,0,0,-1),(1,1,0,1),(0,1,1,-1),(1,0,1,-1)):
                    terms,e,skip=pair(X[h0],Y[h1]);err[t]+=e;omitted+=skip
                    for b in terms:
                        # Do not use threshold skips. The high/low singular zero term is either omitted after exact zero multiplication, or included.
                        if np.any(b):nonzerop+=1
                        q[t]=sum_into(q[t],b,sgn);kapp[t]+=1
            if not any(kapp) and not (np.any(ex) or np.any(ey)):continue
            slots+=1
            for v in range(12):
                for w in range(12):
                    for l,(x,xx) in enumerate(((dr,ex),(di,ey))):
                        p,z0,E=(F(float(z[v,w])) for z in q[l])
                        k=kapp[l]; gamma=F(k,(1<<53)-k)
                        delta=abs(F(float(x[v,w]))-F(int(xx[v,w]),td))
                        rows[v]+=abs(p+z0)+gamma*E/(1-gamma)+delta+err[l]
        out=max(out,max(rows))
    return out,slots,paths,nonzerop,omitted
out=[]
with np.errstate(divide='ignore',over='ignore',invalid='ignore'):
    for j,AP in enumerate((True,False)):
        D,A=z['make'](z['geo'](1),AP);e,o=z['ep'],z['op']
        T,td=r['exactS'](D,e,o);v=np.repeat((-1,0,1,1,0,-1,1,0),12)
        TT=tuple(x*(1<<(v[:,None]+v[None,:]+2)) for x in T);tt=td*4
        L,U=r['blocklu']((TT[0]+1j*TT[1])/tt)
        exact,sb=r['residual_num'](TT,tt,L,U)
        t=time.perf_counter();R,ns,np0,nonzero,omitted=resid(TT,tt,L,U);hilo=time.perf_counter()-t
        t=time.perf_counter();prior,_,_=a['D'](TT,tt,L,U);eft=time.perf_counter()-t
        assert ns==sb and exact<=R<3*exact and exact<=prior
        f=r['certify'];gg=f.__globals__;old=gg['residual_num']
        try:
            gg['residual_num']=lambda *x:(R,ns)
            lo,hi,_=f(TT,tt,L,U,len(o))
        finally:gg['residual_num']=old
        dl,dh=ln(F(2));lo-=12*dh;hi-=12*dl
        ref=list(map(F,r['r']['out'][j]['log_abs_native_Pf']))
        assert lo<=ref[0]<=ref[1]<=hi and hi-lo<F(1,10**9)
        out.append(dict(AP=AP,exact_residual=float(exact),hilo_bound=float(R),prior_EFT_bound=float(prior),
          direct_CRT_contained=True,positive_native_orientation_independent=True,logpf_width=float(hi-lo),
          absolute_logpf=[dec(lo,0,20),dec(hi,1,20)],fixture_hilo_seconds=hilo,fixture_eft_seconds=eft,
          block_products=np0,real_gemm_calls=16*np0-omitted,exact_structural_zero_real_GEMMs_omitted=omitted,generic_nonzero_rounded_gemm_outputs=nonzero))
N=31386665
print(json.dumps(dict(status='PASS',N2_actual=out,N6_PLANNED=dict(
    no_factor_or_residual_run=True,block_products=N,worst_real_GEMMs=N*16,
    worst_real_MACs=N*16*12**3,old_scalar_EFT_ops=4121947941120),
    no_extrapolated_sparsity=True,thermal_trace_error_certified=False),indent=2))
