import numpy as np
import ward_sample as w
from wilson_gauge import geometry, initial, curvature

def project(field, f, dp, mask, origin, gamma):
    # Factorized coefficient then point-source contraction, as in pinned projections.
    L=np.einsum('xpi,pab,bc->xaic',f,w.BIVECTOR,gamma,optimize=True)
    p=np.einsum('xaib,xbidj->adj',L[mask],dp[mask],optimize=True)
    srcE=np.einsum('pi,pab->iab',field[origin,:3],w.BIVECTOR[:3])
    srcB=np.einsum('pi,pab->iab',field[origin,3:],w.BIVECTOR[3:])
    out=[]
    for src in (srcE,srcB,srcE+srcB):
        v=-np.einsum('adj,jdb->ab',p,src,optimize=True)
        out.append([np.trace(v),np.trace(w.GAMMA[0]@v)])
    return np.asarray(out)

def temporal_D4(field,prop,geo,walk,rot,origin=0):
    d=geo[0][:,0]; n=int(d.max())+1; t=n//3
    assert d[origin]==0 and 0<t<n-1
    R=rot[0]; Rg=R*np.where(d==n-1,-1,1)[:,None,None]
    p=prop.reshape(len(d),4,3,4,3)
    dF=np.einsum('xij,xpj->xpi',Rg,field[walk[0]])-field
    dp=np.einsum('xij,xbjdq->xbidq',R,p[walk[0]])-p
    return np.asarray([project(field,dF,dp,d==s,origin,w.GAMMA[0]) for s in (t-1,t)])

def direct_CW8(field,prop,geo,walk,rot,origin,u,at_time):
    # Compute all 8 signed directions directly, using raw adjoint links
    # for curvature, then contract full matrices through a separate order.
    d=geo[0][:,0]; sl=d==at_time
    spinp=prop.reshape(len(d),4,3,4,3); U=w.adjoint(u)
    J=np.zeros((len(d),4,4,3),complex)
    for a in range(4):
        for k in (0,1):
            s=(-1)**k; y=walk[2*a+k]; A=U[:,a] if k==0 else U[y,a].transpose(0,2,1)
            df=np.einsum('xij,xpj->xpi',A,field[y])-field
            dl=np.einsum('xij,xbjdq->xbidq',rot[2*a+k],spinp[y])-spinp
            J+=s*np.einsum('xpi,pab,bc,xcidj->xadj',df,w.BIVECTOR,w.GAMMA[a],dl,optimize=True)/2
    out=[]
    for rr in (slice(0,3),slice(3,6),slice(0,6)):
        src=np.einsum('pi,pab->iab',field[origin,rr],w.BIVECTOR[rr])
        v=-np.einsum('xadj,jdb->ab',J[sl],src,optimize=True)
        out.append([np.trace(v),np.trace(w.GAMMA[0]@v)])
    return np.asarray(out)


def canonical_temporal(geo,walk,rot,U,field,requests):
    date=geo[0][:,0]; n=int(date.max())+1
    req={}
    for t in requests:
        assert 0<=t<n
        for x in np.flatnonzero(date==t):
            x=int(x); y=int(walk[1,x])
            # Canonical bonds have positive direction and base endpoint.
            # Backward view carries an extra AP field phase only on wrap.
            req[t]=((t,1),((t-1)%n,-1 if t==0 else 1))
            assert walk[0,y]==x
    keys=sorted({s for views in req.values() for s,_ in views})
    idx={s:np.flatnonzero(date==s) for s in keys}
    cache={}
    for s,ii in idx.items():
        dst=walk[0,ii]; gu=U[ii,0]; R=rot[0,ii]
        np.testing.assert_array_equal(R,(-1 if s==n-1 else 1)*gu)
        df=np.einsum('xij,xpj->xpi',gu,field[dst])-field[ii]
        L=np.einsum('xpi,pab,bc->xaic',df,w.BIVECTOR,w.GAMMA[0],optimize=True)
        cache[s]=(ii,dst,R,L)
    return req,cache

def cached_one(field,p,origin,req,cache):
    q=p.reshape(len(field),4,3,4,3)
    source=tuple(np.einsum('pi,pab->iab',field[origin,rr],w.BIVECTOR[rr])
                 for rr in (slice(0,3),slice(3,6),slice(0,6)))
    J={}
    for s,(ii,dst,R,L) in cache.items():
        dp=np.einsum('xij,xbjdq->xbidq',R,q[dst])-q[ii]
        at=np.einsum('xaib,xbidj->adj',L,dp,optimize=True)
        J[s]=np.asarray([[np.trace(v),np.trace(w.GAMMA[0]@v)]
             for v in (-np.einsum('adj,jdb->ab',at,O) for O in source)])
    el=lambda v:v[1]*J[v[0]]
    return J,{s:(el(v[0])-el(v[1]))/2 for s,v in req.items()}


def generalized_rows(u,geo,m,origins):
    walk,rot=w.shifts(u,geo); h,even=w.form(geo,walk,rot,m)
    oddmask=np.ones(len(u),bool); oddmask[even]=False
    q=4+m; nb=12*len(origins)
    b=np.zeros((len(u),4,3,nb),complex)
    for i,x in enumerate(origins): b[x,:,:,12*i:12*i+12]=np.eye(12).reshape(4,3,12)
    cold=w.hop(b,walk,rot)
    ev=(q*b-cold)[even]
    rhs=np.asfortranarray(np.einsum('st,xtib->xsib',w.G5,ev).reshape(-1,nb))
    pinv,i,lg,_=w.factor_solve(h,rhs)
    assert (i-6*len(even))%2==0
    phase=(-1)**((i-6*len(even))//2)
    p=np.zeros_like(b); p[even]=pinv.reshape(-1,4,3,nb)
    p[oddmask]=(b-w.hop(p,walk,rot))[oddmask]/q
    res=float(np.linalg.norm((q*p+w.hop(p,walk,rot)-b).reshape(-1,nb),axis=0).max())
    assert res<1e-8
    field,_=curvature(u,geo)
    req,cache=canonical_temporal(geo,walk,rot,w.adjoint(u),field,(2,))
    marks=[]
    for j,x in enumerate(origins):
        J,D=cached_one(field,p[:,:,:,12*j:12*j+12],x,req,cache)
        marks.append((np.asarray([J[t] for t in (1,2)]),-D[2]))
    return phase,lg/2,res,marks

def replay_translate():
    n=6; m=-1/2592; geo=geometry(n); xyz=geo[0]
    u=initial(n,np.random.default_rng(173),True)
    index={tuple(q):i for i,q in enumerate(xyz)}
    off=np.array([0,1,0,0])
    perm=np.asarray([index[tuple((x+off)%n)] for x in xyz])
    origin0=index[(0,0,0,0)]; origin1=index[(0,1,0,0)]
    assert perm[origin0]==origin1
    phase1,pf1,r1,[anchor,A]=generalized_rows(u,geo,m,(origin0,origin1))
    phase2,pf2,r2,[B]=generalized_rows(u[perm],geo,m,(origin0,))
    assert phase1==phase2 and abs(pf1-pf2)<1e-9
    for a,b in zip(A,B): np.testing.assert_allclose(a,b,atol=2e-11,rtol=1e-10)
    matched=max(np.max(abs(a-b)) for a,b in zip(A,B))
    wrong=max(np.max(abs(a-b)) for a,b in zip(anchor,A))
    assert wrong>1e-6
    print('N6 one axis spatial translation, old origin',origin1,'new',origin0,'phases',phase1,phase2)
    print('source residuals',r1,r2,'log-Pf translation error',abs(pf1-pf2),'matched J/D4 max',matched,'same-field wrong-origin delta',wrong)
    print('old D4',A[1].real.tolist(),'translated D4',B[1].real.tolist())
replay_translate()

