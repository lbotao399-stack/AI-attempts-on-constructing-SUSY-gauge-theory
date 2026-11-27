"""N=4 separated Ward projection using one-link Woodbury, vs pinned native Schur."""
import json, time
import numpy as np
from scipy.sparse import dok_matrix
from scipy.sparse.linalg import splu
from wilson_gauge import geometry, initial, curvature, adjoint
from ward_sample import shifts, PROJECTORS, projections, measure, hop

def sparse_dirac(u,geo,m):
    walk,rot=shifts(u,geo)
    dim=12*len(u)
    D=dok_matrix((dim,dim),dtype=complex)
    for i in range(dim): D[i,i]=4+m
    for i,(n,r) in enumerate(zip(walk,rot)):
        for x,y in enumerate(n):
            block=-np.kron(PROJECTORS[i],r[x])
            for j,k in zip(*np.nonzero(block)):
                row,col=12*x+j,12*y+k
                D[row,col]=D.get((row,col),0)+block[j,k]
    return splu(D.tocsc())

def main():
    N,m,origin,mu=4,1.,0,0
    geo=geometry(N); xyz,plus,_=geo; dest=int(plus[origin,mu])
    u=initial(N,np.random.default_rng(0),False)
    # Fixed noncommuting literal exterior near both observation slices.
    u[origin,1]=[12/13,5/13,0,0]
    u[origin,2]=[15/17,0,8/17,0]
    u[dest,1]=[3/5,0,0,4/5]
    u[int(plus[dest,0]),2]=[4/5,3/5,0,0]
    dim=12*len(u)
    I=np.eye(12)
    seed=np.zeros((dim,12),complex);seed[:12]=I
    idx=np.r_[np.arange(12),12*dest+np.arange(12)]
    E=np.zeros((dim,24),complex);E[idx]=np.eye(24)
    tic=time.monotonic()
    lu=sparse_dirac(u,geo,m)
    L=lu.solve(E);B=lu.solve(seed);G=L[idx];rs=B[idx]
    tprep=time.monotonic()-tic
    ref=measure(u,geo,m);p0=ref["log_abs_pf"];s0=ref["sign"];assert s0==1
    rot0=adjoint(u[origin,mu])
    rows=[]
    for q in ((1,0,0,0),(3/5,4/5,0,0),(5/13,0,12/13,0),(8/17,0,0,15/17)):
        w=u.copy();w[origin,mu]=q
        tic=time.monotonic()
        dr=adjoint(w[origin,mu])-rot0
        Delta=np.zeros((24,24),complex)
        Delta[:12,12:]=-np.kron(PROJECTORS[2*mu],dr)
        Delta[12:,:12]=-np.kron(PROJECTORS[2*mu+1],dr.T)
        # Explicit non-BLAS contraction: do not inherit backend FP flags.
        assert all(np.isfinite(v).all() for v in (Delta,G,rs,L,B))
        contract=lambda a,b:np.einsum("ij,jk->ik",a,b,optimize=False)
        DG,drs=contract(Delta,G),contract(Delta,rs)
        K=np.eye(24)+DG
        assert all(np.isfinite(v).all() for v in (DG,drs,K))
        correction=np.linalg.solve(K,drs)
        assert np.isfinite(correction).all()
        product=contract(L,correction)
        phi=B-product
        assert all(np.isfinite(v).all() for v in (product,phi))
        walk,R=shifts(w,geo)
        vec=phi.reshape(-1,4,3,12)
        residue=np.linalg.norm(((4+m)*vec+hop(vec,walk,R)).reshape(dim,12)-seed,axis=0).max()
        clovers,_=curvature(w,geo)
        channels=projections(clovers,phi,geo,origin)
        ds,dl=np.linalg.slogdet(K)
        assert abs(ds-1)<2e-12
        pf_rel=np.exp(dl/2)
        elapsed=time.monotonic()-tic
        tic=time.monotonic();native=measure(w,geo,m); tnative=time.monotonic()-tic
        assert native["sign"]==s0 and residue<1e-11 and abs(dl/2-(native["log_abs_pf"]-p0))<3e-10
        nchan=np.asarray(native["channels"])
        err=float(np.max(np.abs(channels-nchan)))
        assert err<2e-11 and np.max(abs(channels))>1e-7
        rows.append(dict(q=q,rank=int(np.linalg.matrix_rank(Delta)),max_channel_error=err,
           residual=float(residue),pf_log_ratio_error=float(abs(dl/2-(native["log_abs_pf"]-p0))),
           full_probe=channels[2].tolist(),full_mark_relative_to_reference_pf=(pf_rel*channels[2]).tolist(),
           update_seconds=round(elapsed,4),native_seconds=round(tnative,4)))
    # Actual two-field Ward mark, same ordered channel dictionary as #53.
    x,y=(np.asarray(rows[i]["full_mark_relative_to_reference_pf"]) for i in (1,2))
    denominator=x[0,0]*y[1,1]-x[0,1]*y[1,0]
    numerator=x[2,1]*y[1,0]-x[2,0]*y[1,1]
    assert abs(denominator)+abs(numerator)>1e-10
    out=dict(N=N,mass=m,source_origin=origin,chi_separation=N//3,
             update_block=24,dirac_size=dim,setup_seconds=round(tprep,4), contraction="explicit np.einsum optimize=False; finite inputs and all update intermediates verified",
             scope="fixed exterior variable-level, float cross-check; no Haar or physical sign",
             two_field=dict(denominator=float(denominator),numerator=float(numerator)),rows=rows)
    print(json.dumps(out,indent=2))

if __name__=="__main__": main()
