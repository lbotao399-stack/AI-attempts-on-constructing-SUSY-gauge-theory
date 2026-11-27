import datetime,json,math,resource,sys,time
from pathlib import Path
import numpy as np
from scipy.linalg import lu_factor,lu_solve
P=Path(__file__).resolve().parent
sys.path[:0]=[str(P.parent/'patched'),str(P.parent/'rank2_minor_v3')]
from e07_minors import complete_pivots,parity
from wilson_gauge import initial,geometry
from hermitian import factor_solve
import ward_sample as w

def logphase(ids,p):
    if len(p)*2!=len(ids):raise ValueError('incomplete pivot list')
    v=np.asarray(p)
    return float(np.log(abs(v)).sum()),complex(parity(ids)*np.prod(v/abs(v)))

def projected_skew_tail(S,R):
    # R columns are not unit vectors: they include the odd contact projection.
    n=len(S); ids,p,tail=complete_pivots(S,2)
    assert len(p)*2==n-2 and abs(tail)>1e-8
    T=S[np.ix_(ids,ids)]; A=T[:-2,:-2]; B=T[:-2,-2:]
    orig_R=R[ids]; fa=lu_factor(A)
    xt=-lu_solve(fa,B)
    E=T[-2:,-2:]-np.einsum('ab,bc->ac',B.T,xt)
    e=E[0,1]
    assert abs(e-tail)<=1e-9*abs(e)
    X=np.vstack([xt,np.eye(2)]); Ji=np.array([[0,-1],[1,0]])
    small=np.einsum('ab,ac->bc',X,orig_R) # X^T R, no conjugation
    product=np.einsum('ab,bc,cd->ad',X,Ji,small)
    product[:-2]+=e*lu_solve(fa,orig_R[:-2])
    idsA,pA,_=complete_pivots(A)
    logA,phaseA=logphase(idsA,pA)
    logPf=logA+math.log(abs(e)); phasePf=parity(ids)*phaseA*e/abs(e)
    return product[np.argsort(ids)]/e, logPf,phasePf,abs(e),float(min(abs(np.asarray(pA))))

def main():
    start=time.monotonic(); n=4;m=-1/2592;q=4+m; seed=173
    g=geometry(n); xyz=g[0]; V=len(xyz); N=V*12
    U=initial(n,np.random.default_rng(seed),True)
    i=np.ascontiguousarray(U,dtype='<f8')
    import hashlib
    field_sha=hashlib.sha256(i.tobytes()).hexdigest()
    walk,rot=w.shifts(U,g)
    h,even=w.form(g,walk,rot,m); ne=len(even); odd=np.flatnonzero(xyz.sum(axis=1)%2==1)
    C=w.GAMMA[0]@w.GAMMA[2]; C12=np.kron(C,np.eye(3))
    F=np.kron(C@w.G5,np.eye(3))
    A=np.einsum('ab,ebf->eaf',F,h.reshape(ne,12,-1)).reshape(12*ne,-1)/q
    np.testing.assert_allclose(A.T,-A,atol=4e-15,rtol=0)
    A=(A-A.T)/2
    sites=[int(even[0]),int(odd[0])]
    ids=[sites[0]*12+k for k in (0,8)]+[sites[1]*12+k for k in (3,10)]
    b=np.zeros((N,len(ids)),complex); b[ids,np.arange(len(ids))]=1
    b=b.reshape(V,4,3,-1)
    b_odd=b.copy();b_odd[even]=0
    B_eff=b[even]-w.hop(b_odd,walk,rot)[even]/q
    R=np.einsum('ab,ebf->eaf',C12,B_eff.reshape(ne,12,-1)).reshape(12*ne,-1)
    eprop,log_S,phase_S,skew_tail,min_pivot=projected_skew_tail(A,R)
    prop=b_odd/q;prop[even]=eprop.reshape(ne,4,3,-1)
    e_only=prop.copy();e_only[odd]=0
    prop[odd]-=w.hop(e_only,walk,rot)[odd]/q
    resid=float(np.max(np.linalg.norm((q*prop+w.hop(prop,walk,rot)-b).reshape(N,-1),axis=0)))
    assert resid<1e-11
    del A, R
    # Full native dense D assembled natively in chunks; never hold all its identity/H at once.
    D=np.zeros((N,N),complex,order='F')
    for a in range(0,N,48):
        z=np.arange(a,min(N,a+48)); B=np.zeros((N,len(z)),complex); B[z,np.arange(len(z))]=1
        D[:,z]=q*B+w.hop(B.reshape(V,4,3,len(z)),walk,rot).reshape(N,-1)
    lu,dpiv=lu_factor(D,overwrite_a=True,check_finite=True)
    direct=lu_solve((lu,dpiv),b.reshape(N,-1))
    err=float(np.max(abs(direct-prop.reshape(N,-1)))); assert err<1e-11
    log_D=float(np.log(abs(np.diag(lu))).sum())
    del D,lu
    # Completely independent original sign / log det from even Schur Hermitian inertia.
    rhs=np.zeros((len(h),1),complex);rhs[0,0]=1
    _,neg,logdet,hmin=factor_solve(h,rhs)
    offset=(neg-6*ne)
    assert offset%2==0
    sign_legacy=(-1)**((offset//2)%2)
    log_full=log_S+6*len(odd)*math.log(q)
    assert abs(log_full-log_D/2)<3e-9
    assert abs(log_full-logdet/2)<3e-9
    # Compute the unit phase of Pf(C_site) by alternating pivots.
    i_c,pc,_=complete_pivots(C12)
    log_C,phase_C=logphase(i_c,pc); assert abs(log_C)<1e-12
    # Even/odd site permutations use 12×12 block swaps, parity +1.
    exact_phase_C=min((1,-1,1j,-1j),key=lambda z:abs(z-phase_C))
    assert abs(phase_C-exact_phase_C)<1e-12 and exact_phase_C**V==1
    phase_full=phase_S*(exact_phase_C**len(odd))
    assert abs(phase_full.imag)<1e-9 and int(np.sign(phase_full.real))==sign_legacy
    print(json.dumps(dict(start_utc=start_utc,end_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),seed=seed,field_sha256=field_sha,
        native_side=n,source_ids=ids,q=q,n_even=len(h),full_n=N,
        selected_dense_vs_skew_max=err,native_operator_residual=resid,
        log_pf=log_full,log_pf_vs_full_direct=abs(log_full-log_D/2),log_pf_vs_native_inertia=abs(log_full-logdet/2),
        oriented_skew_phase=[phase_S.real,phase_S.imag],native_pf_sign=sign_legacy,C_site_phase=[exact_phase_C.real,exact_phase_C.imag],
        minimum_even_border_pivot=min_pivot,tail_abs=skew_tail,native_hermitian_min_pivot=hmin,
        elapsed_s=time.monotonic()-start,mac_peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        notes='N4 regular test only, no native N6 solve, no chains'),indent=2))
start_utc=datetime.datetime.now(datetime.timezone.utc).isoformat()
if __name__=='__main__':main()

