"""Contraction-only helper; no factorization, solve, network, or sample chain."""
import hashlib
from fractions import Fraction
import numpy as np

FIELD_SHA='f4dfe913167fb602347fab4a075cc0e635a1828f8ac57e833af2c316688cbe5d'
def contract(u,geo,prop,*,native,mass=Fraction(-1,5184),origin=0):
    """Use independently verified pinned ward_sample as `native`.
    Axes returned: [sink_time, sink E/B, source E/B, spin projector].
    """
    if mass!=Fraction(-1,5184) or origin!=0:raise ValueError('different mass or origin')
    if u.shape!=(1296,4,4) or hashlib.sha256(np.ascontiguousarray(u,dtype='<f8').tobytes()).hexdigest()!=FIELD_SHA:
        raise ValueError('raw field is not 700050')
    p=np.asarray(prop)
    if p.shape not in ((1296,4,3,12),(1296,4,3,4,3)) or p.dtype!=np.complex128 or not np.isfinite(p).all():
        raise ValueError('need native complex128 point-source 12 columns')
    t=geo[0][:,0]
    if not np.array_equal(np.bincount(t),np.full(6,216)) or t[origin]!=0:
        raise ValueError('need literal N6 AP time geometry')
    p=p.reshape(1296,4,3,12)
    walk,rot=native.shifts(u,geo)
    res=(4+float(mass))*p+native.hop(p,walk,rot)
    res[origin]-=np.eye(12).reshape(4,3,12)
    residual=float(np.max(np.linalg.norm(res.reshape(-1,12),axis=0)))
    if not np.isfinite(residual) or residual>1e-8:
        raise ValueError('not the anchored original point-source solve')
    F,_=native.curvature(u,geo)
    rr=(slice(0,3),slice(3,6))
    # Keep the literal C-source relation and Wick overall minus in native.projections.
    L=[np.einsum('xpi,pab->xaib',F[:,r],native.BIVECTOR[r]) for r in rr]
    source=[np.einsum('pi,pab->iab',F[origin,r],native.BIVECTOR[r]) for r in rr]
    p=p.reshape(1296,4,3,4,3)
    T=np.empty((6,2,2,4,4),dtype=complex)
    for x in range(6):
        z=t==x
        for s,ell in enumerate(L):
            at=np.einsum('xaib,xbidj->adj',ell[z],p[z])
            for o,O in enumerate(source):
                T[x,s,o]=-np.einsum('adj,jdb->ab',at,O)
    projected=np.stack([np.trace(T,axis1=-2,axis2=-1),np.einsum('ab,xyzba->xyz',native.GAMMA[0],T)],axis=-1)
    if np.max(abs(projected.imag))>2e-9*max(1,np.max(abs(projected.real))):
        raise ValueError('complex physical-basis projection outside native tolerance')
    B=projected.real
    ref=native.projections(F,p,geo,origin)[:,0,:]
    legacy=np.vstack([B[2].sum(axis=0),np.sum(B[2],axis=(0,1))])
    np.testing.assert_allclose(legacy,ref,atol=2e-12,rtol=2e-12)
    return dict(EB_source_B=B[:,0,1], BB_source_B=B[:,1,1],
        all_projected=B,ordered_wick_spin_tensor=T,legacy_chi_time2=legacy,
        native_source_residual=residual)

def reflected_point(projected):
    """Source origin0 fixed; time-site (not time bond) Pin reflection."""
    G=np.asarray(projected)
    if G.shape!=(6,2,2,2):raise ValueError('need original all-time point E/B deck')
    ix=np.array((0,5,4,3,2,1))
    phase=np.array((1,-1,-1,-1,-1,-1))
    return G[ix]*phase[:,None,None,None]*np.array((1,-1))[None,None,None,:]

