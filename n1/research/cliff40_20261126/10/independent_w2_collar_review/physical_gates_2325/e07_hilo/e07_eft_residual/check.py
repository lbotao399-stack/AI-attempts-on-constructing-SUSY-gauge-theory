from pathlib import Path
from contextlib import redirect_stdout
from fractions import Fraction as F
import sys,runpy,io,json,hashlib,numpy as np
sys.dont_write_bytecode=True
base=Path(sys.argv[1]);native=Path(sys.argv[2]);old=sys.argv
src=base/'e07_N6_residual_cost_guard'/'check.py'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='1c5d5860565e8199549e4917e51f1c8cfb823b0ac5a323e62893525e8284f654'
sys.argv=[str(src),str(base),str(native)]
with redirect_stdout(io.StringIO()):h=runpy.run_path(str(src))
sys.argv=old
r=h['r'];z=h['z'];ln=r['ln'];dec=r['dec']
SPLIT=2**27+1
def checked(A):
    f=abs(A[np.nonzero(A)])
    if not len(f):return
    if not np.isfinite(f).all() or np.min(f)<2.**-200 or np.max(f)>2.**32:
        raise ArithmeticError('EFT_RANGE')
def split(x):
    c=SPLIT*x
    big=c-x
    hi=c-big
    return hi,x-hi
def term(a,b,ah,al,bh,bl):
    p=a*b
    x=p-ah*bh
    y=x-al*bh
    z=y-ah*bl
    return p,al*bl-z
def add(st,p,e,sign):
    s,t,E=st
    if sign<0:p=-p;e=-e
    q=s+p
    zz=q-s
    es=(s-(q-zz))+(p-zz)
    t=t+es
    t=t+e
    E=E+abs(es)
    E=E+abs(e)
    return q,t,E
def init(a):
    return (a.copy(),np.zeros_like(a),np.zeros_like(a))
def D(T,td,L,U):
    # Exact binary64 real products of each complex input component are decomposed by EFT.
    n=len(L)//12;mx=F(0);cnt=slots=0
    for A in (L.real,L.imag,U.real,U.imag):checked(A)
    sp={};su={}
    s=lambda i:slice(12*i,12*i+12)
    for i in range(n):
        for j in range(n):
            a=L[s(i),s(j)];b=U[s(i),s(j)]
            for mat,key in ((a,sp),(b,su)):
                if np.any(mat):key[i,j]=(mat.real,mat.imag,*split(mat.real),*split(mat.imag))
    for i in range(n):
        bound=[F(0)]*12
        for j in range(n):
            ix=s(i),s(j);ex,ey=(a[ix] for a in T)
            dr=ex/td;di=ey/td;checked(dr);checked(di)
            qr,qi=init(dr),init(di)
            npath=0
            for k in range(n):
                if (i,k) not in sp or (k,j) not in su:continue
                npath+=1;cnt+=1
                a,b=sp[i,k],su[k,j]
                for q in range(12):
                    x=tuple(t[:,q,None] for t in a)
                    y=tuple(t[None,q,:] for t in b)
                    # Each applicable dot residual starts at Dhat and subtracts LU.
                    p,e=term(x[0],y[0],x[2],x[3],y[2],y[3]);qr=add(qr,p,e,-1)
                    p,e=term(x[1],y[1],x[4],x[5],y[4],y[5]);qr=add(qr,p,e,1)
                    p,e=term(x[0],y[1],x[2],x[3],y[4],y[5]);qi=add(qi,p,e,-1)
                    p,e=term(x[1],y[0],x[4],x[5],y[2],y[3]);qi=add(qi,p,e,-1)
            if not npath and not (np.any(ex) or np.any(ey)):continue
            slots+=1
            assert all(np.isfinite(a).all() for a in (*qr,*qi))
            # Each real coordinate accumulates two corrections per 24 products/path.
            ne=48*npath
            gamma=F(ne,(1<<53)-ne)
            for a in range(12):
                for b in range(12):
                    for q,dh,eno in ((qr,dr,ex),(qi,di,ey)):
                        high,low,sumerr=(F(float(y[a,b])) for y in q)
                        eta=gamma*sumerr/(1-gamma)
                        derror=abs(F(float(dh[a,b]))-F(int(eno[a,b]),td))
                        bound[a]+=abs(high+low)+eta+derror
        mx=max(mx,max(bound))
    return mx,slots,cnt
out=[]
with np.errstate(divide='ignore',invalid='ignore',over='ignore'):
    for j,ap in enumerate((True,False)):
        D0,A=z['make'](z['geo'](1),ap);e,o=z['ep'],z['op']
        T,td=r['exactS'](D0,e,o);ee=(-1,0,1,1,0,-1,1,0);v=np.repeat(ee,12)
        sc=1<<(v[:,None]+v[None,:]+2); TT=tuple(x*sc for x in T); tt=td*4
        L,U=r['blocklu']((TT[0]+1j*TT[1])/tt)
        R0,s0=r['residual_num'](TT,tt,L,U)
        rb,sb,cnt=D(TT,tt,L,U)
        assert s0==sb and 0<R0<=rb and rb<2*R0
        B,paths,skips=h['fp_envelope'](TT,tt,L,U);assert cnt==paths and B>100*rb
        # Reuse independently reviewed phase/inverse-norm/pivot determinant checks;
        # replace only the bound on the exact same matrix residual.
        f=r['certify'];gg=f.__globals__;prev=gg['residual_num']
        try:
            gg['residual_num']=lambda *args:(rb,sb)
            lo,hi,ev=f(TT,tt,L,U,len(o))
        finally:gg['residual_num']=prev
        l2,h2=ln(F(2));t=12*sum(ee)
        lo-=t*h2;hi-=t*l2
        ref=list(map(F,r['r']['out'][j]['log_abs_native_Pf']))
        assert lo<=ref[0]<=ref[1]<=hi and hi-lo<F(1,10**9)
        out.append(dict(AP=ap,EFT_bound=float(rb),exact_bound=float(R0),prior_BLAS_bound=float(B),
            relative_to_exact_bound=float(rb/R0),log_pf_width=float(hi-lo),
            actual_outward_log_pf_interval=[dec(lo,0,20),dec(hi,1,20)],
            contains_independent_CRT=True,pointwise_original_orientation=True,
            phase_disk_radius_upper=ev['phase_disk_radius_upper'],real_scalar_products=cnt*4*12**3))
N=31_386_665
np0=N*4*12**3
print(json.dumps(dict(status='PASS',N2_scaled_native=out,N6_PLAN_ONLY=dict(
    block_products=N,real_products=np0,scalar_fp_ops_est_pre_split=19*np0,
    factor_or_residual_execution=False),thermal_trace_error_certified=False,negative_mass_sign_certified=False),indent=2))
