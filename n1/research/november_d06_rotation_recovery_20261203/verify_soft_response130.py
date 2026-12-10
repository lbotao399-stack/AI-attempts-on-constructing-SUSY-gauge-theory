"""Exact finite geometry and likelihood checks; not a continuum proof.
The last diagnostic uses the realified integer 4D all-AP Wilson stencil,
not a scalar proxy, and the actual truncated Chebyshev trace coefficients.
"""
from hashlib import sha1
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from math import comb, prod
from random import Random

here=Path(__file__).resolve().parent
pins={
'compressed_gibbs_heatbath.md':('d06_r78','69cec95f49d52927e6a12e564e7cd27e2de68d43'),
'soft127.md':('r127_research','8befc7180a636b7208879086355386cc75bf18de'),
'soft_overlap_crossreview127.md':('r127_research','a6479e6130330aaf3042ef60c235efa9e580819b'),
'soft_residual129.md':('r129_research','9d4a1e644a99172f09ed3ad5409f061b3d03c0c6'),
'soft_residual_review129.md':('r129_research','16b22108b7d6e197ff56b4c8d89399f65dfd270e'),
'slice_form129.md':('r129_research','9aac4b2aeffd623a8d4f6cee8255ec06244d7d37')}
for f,(folder,h) in pins.items():
    candidates=[here/f,here.parent/folder/f]
    assert any(p.is_file() and (lambda b:sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h)(p.read_bytes()) for p in candidates),f
# Exact doubled AP midpoint clock: even slots contain 3 spatial links per
# site, odd slots the stored temporal links. Reflection transports both.
windows=geom=0
for N,H in [(256,2),(384,4),(512,6),(768,9),(1200,13)]:
    M=2*N; h0=5*H+5
    for u in [h0,2*h0]:
        v=u-h0
        for D in [2,H]:
            if D<2:continue
            def sets(u):
                l=1-N+2*u;r=1-2*u
                seq=lambda a,b:{t%M for t in range(a,b+1)}
                I=seq(l+2*H+1,r-2*H-1)
                O=seq(r+2*H+1,l-2*H+M-1)
                B=seq(l+2*H-D+1,l+2*H)|seq(r-2*H,r-2*H+D-1)
                C=seq(l-2*H,l-2*H+D-1)|seq(r+2*H-D+1,r+2*H)
                A=seq(l-2*H,l+2*H)|seq(r-2*H,r+2*H)
                inert=seq(l-H,l+H)|seq(r-H,r+H)
                innerC=seq(l-2*H+D,r+2*H-D)
                outerC=set(range(M))-innerC-C
                innerB=I;outerB=set(range(M))-B-innerB
                return A,B,C,I,O,inert,innerC,outerC,innerB,outerB
            A,B,C,I,O,E,IC,OC,IB,OB=sets(u);Bn=sets(v)[1]
            assert len(A|I|O)==M and len(A)+len(I)+len(O)==M
            assert B.isdisjoint(C) and len(B)==len(C)==2*D
            assert E<=A-B-C and Bn<=OC and B<=IC
            sig=lambda t:(2-N-t)%M
            assert {sig(t) for t in B}==B and {sig(t) for t in C}==C
            for start in range(M):
                for diameter in range(D+1):
                    V={(start+k)%M for k in range(diameter+1)}
                    if V&I:assert V&A<=B
                    if V&O:assert V&A<=C
                    assert not(V&I and V&O)
                    assert not(V&IC and V&OC)
                    assert not(V&IB and V&OB)
                    assert not(V&E and V&I) and not(V&E and V&O)
                    windows+=1
            geom+=1
# All-AP actual stored-link reflection formula on all four axes and even
# torus: a temporal positive edge at t reflects to negative at sig(t),
# canonical storage at sig(t)-1. Check its midpoint and spin-frame AP sign.
stored=0
for N in [12,20,40,64]:
    c=1-N//2
    sig=lambda t:(c-t)%N
    rs=lambda t: -1 if ((c-t)//N)%2 else 1
    for t in range(N):
        for mu in range(4):
            base=sig(t)-(mu==0); base%=N
            assert (2*base+(mu==0))%(2*N)==(2-N-(2*t+(mu==0)))%(2*N)
            if mu==0:
                t2=(t+1)%N
                ap_old=(-1 if t==N-1 else 1)
                ap_new=(-1 if sig(t)==0 else 1)
                assert rs(t)*rs(t2)*ap_old==ap_new
            stored+=1
# Exact finite local Gibbs fixture (not Wilson simulation), with hard
# zeros untouched by the active/dead swaps, odd two-arm mass-like mark and
# genuinely hidden inside/outside fields. All sums and covariance ratios
# are rational; tests include orbit and nested prediction monotonicities.
states=list(product((0,1),repeat=12))
Y=(2,3,4,7,8,9);B=(2,9);C=(4,7);Bn=(5,6);A=B+C
def key(x,indices):return tuple(x[i] for i in indices)
def swap(x,i,j):
    y=list(x);y[i],y[j]=y[j],y[i];return tuple(y)
def src(x):return x[0]-x[11]+2*(x[1]-x[10])
fixture=checked=strict=deadflips=positive_orbits=zero_orbits=0
for flag in range(5):
    def weight(x):
        if flag%2 and x[0]==x[11]==1:return 0
        if flag>=2 and x[5]==x[6]==1:return 0
        # Symmetric but nonuniform arm couplings and site prices.
        w=1
        for k in range(12):
            j=(k+1)%12
            typ=min(k,(10-k)%12)
            w*=(2+((typ+flag)%5)*(x[k]==x[j])+x[k]+x[j])
        for k in range(12):
            typ=min(k,11-k)
            w*=(1+x[k]*(1+(typ+2*flag)%4))
        return w
    w={x:weight(x) for x in states}
    assert all(w[x]==w[x[::-1]] for x in states)
    xs=[x for x in states if w[x]]
    Z=sum(w.values()); assert sum(w[x]*src(x) for x in xs)==0
    def cond(indices=None,fn=src,custom=None):
        den=defaultdict(Q);num=defaultdict(Q)
        for x in xs:
            q=custom(x) if custom else key(x,indices)
            den[q]+=w[x];num[q]+=w[x]*fn(x)
        return {q:num[q]/den[q] for q in den},den
    fy,_=cond(Y);fb,wB=cond(B);gc,wC=cond(C);gn,wN=cond(Bn)
    fa,wA=cond(A)
    f=lambda x:fb[key(x,B)]
    g=lambda x:gc[key(x,C)]
    h=lambda x:gn[key(x,Bn)]
    cond_fc,_=cond(C,f);cond_gn,_=cond(Bn,g)
    assert cond_fc==gc and cond_gn==gn
    for x in xs:
        assert fy[key(x,Y)]==f(x)==fa[key(x,A)]
        xx=swap(x,3,8)
        assert w[xx]>0 and f(xx)==f(x)
        deadflips+=int(xx!=x)
    avg=lambda fn:sum(Q(w[x],Z)*fn(x) for x in xs)
    e=avg(lambda x:f(x)**2)
    eg=avg(lambda x:g(x)**2);en=avg(lambda x:h(x)**2)
    d1=avg(lambda x:(f(x)-g(x))**2)
    d2=avg(lambda x:(g(x)-h(x))**2)
    assert e>0 and e-en==d1+d2
    lam=lambda x:Q(w[swap(x,2,9)],w[x])
    rr,_=cond(A,lam);cc,_=cond(A,lambda x:(src(x)-f(x))*lam(x))
    # Conditional tilted marginal log derivative (finite exact test at 0).
    qmax=max([Q(1)]+[lam(x) for x in xs])
    orbitA=lambda x:min(key(x,A),key(swap(x,2,9),A))
    orbitFull=lambda x:min(x,swap(x,2,9))
    G=lambda x:(x[4]+x[7])%2==0 # orbit-invariant active box subset
    obs=lambda x:(orbitA(x),None if G(x) else key(x,A))
    full=lambda x:(orbitFull(x),None if G(x) else x)
    of,_=cond(fn=f,custom=obs);ff,_=cond(fn=f,custom=full)
    di=avg(lambda x:(f(x)-of[obs(x)])**2)
    df=avg(lambda x:(f(x)-ff[full(x)])**2)
    de=avg(lambda x:(ff[full(x)]-of[obs(x)])**2)
    assert d1>=di==df+de and df>0
    strict+=int(de>0)
    response=0;price=0
    for a,wgt in wA.items():
        aa=(a[1],a[0],a[2],a[3])
        r=rr[a];c=cc[a];delta=fa[aa]-fa[a]
        assert r==Q(wA[aa],wgt) and 0<r<=qmax
        assert delta==c/r
        assert fa[aa]==-fa[a]
        # Normalized derivative of the conditional expectation of ratio:
        # derivative (N0+sN1)/(Z0+sZ1) at s=0 equals cc.
        source_num=sum(w[x]*src(x)*lam(x) for x in xs if key(x,A)==a)
        source_den=sum(w[x]*src(x) for x in xs if key(x,A)==a)
        assert c==(source_num-r*source_den)/wgt
        if (a[2]+a[3])%2==0:
            lhs=Q(wgt,Z)*c*c/(2*r*(1+r));rhs=Q(wgt,Z)*c*c/(4*qmax*qmax)
            assert lhs>=rhs
            response+=lhs;price+=rhs
        checked+=1
    assert di==response>=price>0
    # At each observed orbit the exact global odd orientation variance.
    groups=defaultdict(list)
    for a,wa in wA.items():groups[min(a,(a[1],a[0],a[2],a[3]))].append(a)
    for rep,items in groups.items():
        total=sum(wA[a] for a in items)
        if len(items)==2:
            a,b=items;p=Q(wA[a],total);m=p*fa[a]+(1-p)*fa[b]
            assert p*(fa[a]-m)**2+(1-p)*(fa[b]-m)**2==4*p*(1-p)*fa[a]**2
            positive_orbits+=1
        else:
            assert fa[items[0]]==0
            zero_orbits+=1
    fixture+=1
assert strict==fixture and deadflips>0
print(f'PASS {len(pins)} source pins; {geom} true collar/strip geometries {windows} complete support windows incl wrap; {stored} AP midpoint reflection/store checks; {fixture} exact local Gibbs hidden-state fixtures; {checked} true marginal likelihood derivative/price tests, {strict} strict observed-variance gains, {deadflips} genuine inert bit edits and {positive_orbits}/{zero_orbits} paired/fixed orbit checks.')

# Actual finite original Wilson spin/color/site stencil, not a Gibbs surrogate.
# Integer realification of complex spin matrix, rational noncommuting SU2
# adjoints with denominator 37^2. The rectangular 40x2^3 AP torus is only a
# finite support/mixed-trace diagnostic. The equal-even continuum geometry
# was checked above and is proved at the stated symbolic cutoff.
import numpy as np
from scipy.sparse import coo_matrix
N=(40,2,2,2); pts=list(product(*(range(n) for n in N))); index={x:i for i,x in enumerate(pts)}
rng=Random(40130);qpool=[(37,0,0,0)]+[tuple([35]+[sg*12*(ax==h) for h in range(3)]) for ax in range(3) for sg in (1,-1)]
def qm(a,b):
    w,x,y,z=a;W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def qi(a):return a[0],-a[1],-a[2],-a[3]
def Ad(a):return np.array([[qm(qm(a,(0,int(j==0),int(j==1),int(j==2))),qi(a))[1+i] for j in range(3)] for i in range(3)],dtype=np.int64)
assert qm(qpool[1],qpool[3])!=qm(qpool[3],qpool[1])
def shift(x,i,d):return tuple((a+d)%N[i] if j==i else a for j,a in enumerate(x))
def refl(x):return ((1-N[0]//2-x[0])%N[0],)+x[1:]
U={(x,i):rng.choice(qpool) for x in pts for i in range(4)}
E={x for x in pts if x[0] in (39,0,1)}
E2={refl(x) for x in E};assert E.isdisjoint(E2)
U2=U.copy();swapped=seam=0
for x in pts:
    for i in range(4):
        y=shift(x,i,1)
        if (x in E and y in E) or (x in E2 and y in E2):
            if i==0:U2[x,i]=qi(U[shift(refl(x),i,-1),i]);seam+=int(x[0]==39)
            else:U2[x,i]=U[refl(x),i]
            swapped+=int(U2[x,i]!=U[x,i])
assert swapped and seam
faces=0
for L in (U,U2):
    for x in pts:
        for i in range(4):
            for j in range(i+1,4):
                p=qm(qm(L[x,i],L[shift(x,i,1),j]),qm(qi(L[shift(x,j,1),i]),qi(L[x,j])))
                assert p[0]>0
                faces+=1
I2=np.eye(2,dtype=np.complex128);X=np.array([[0,1],[1,0]],dtype=np.complex128);Yp=np.array([[0,-1j],[1j,0]],dtype=np.complex128);Zp=np.diag([1,-1]).astype(np.complex128)
gam=[np.kron(X,I2),np.kron(Yp,I2),np.kron(Zp,X),np.kron(Zp,Yp)]
I4=np.eye(4,dtype=np.complex128)
for i in range(4):
    for j in range(4):
        assert np.array_equal(gam[i]@gam[j]+gam[j]@gam[i],2*I4*(i==j))
def realify(m):
    return np.block([[m.real,-m.imag],[m.imag,m.real]]).astype(np.int64)
proj={(i,d):realify(I4-d*gam[i]) for i in range(4) for d in (1,-1)}
scale=2*37**2; dim=len(pts)*24
def Dmatrix(L,m):
    rows=[];cols=[];data=[]
    for x in pts:
        ir=index[x]*24
        # m is integer counted in units 1/2. Scale clears all denominators.
        diag=4*scale+m.get(x,0)*(scale//2)
        rows.extend(ir+j for j in range(24));cols.extend(ir+j for j in range(24));data.extend([diag]*24)
        for mu in range(4):
            for d in (-1,1):
                y=shift(x,mu,d);ic=index[y]*24
                ap=(-1 if not(0<=x[mu]+d<N[mu]) else 1)
                a=L[x,mu] if d==1 else qi(L[y,mu])
                # physical hopping coefficient -1/2 with common denominator scale
                block=-ap*np.kron(proj[mu,d],Ad(a))
                ii,jj=np.nonzero(block)
                rows.extend(ir+int(i) for i in ii);cols.extend(ic+int(j) for j in jj)
                data.extend(int(block[i,j]) for i,j in zip(ii,jj))
    D=coo_matrix((np.array(data,dtype=np.int64),(rows,cols)),shape=(dim,dim)).tocsr()
    D.sum_duplicates();D.eliminate_zeros()
    return D
def trace_moments(L,m):
    D=Dmatrix(L,m)
    # A priori absolute integer bound: every Q^2 entry, even each absolute
    # accumulation, <= (||D||_1 ||D||_infty)^2. Assert int64 safety *before*
    # both sparse multiplications. Global moment sums use arbitrary integers.
    sd=max(map(int,np.asarray(abs(D).sum(axis=0)).ravel()))
    rd=max(map(int,np.asarray(abs(D).sum(axis=1)).ravel()))
    assert (sd*rd)**2 < 2**63
    Qm=(D.T@D).tocsr();Qm.eliminate_zeros();Q2=(Qm@Qm).tocsr();Q2.eliminate_zeros()
    q1=sum(map(int,Qm.diagonal()))
    q2=sum(int(v)**2 for v in Qm.data)
    q3=0
    for i in range(dim):
        a0,a1=Qm.indptr[i:i+2];b0,b1=Q2.indptr[i:i+2]
        dd=dict(zip(map(int,Q2.indices[b0:b1]),map(int,Q2.data[b0:b1])))
        q3+=sum(int(v)*dd.get(int(j),0) for j,v in zip(Qm.indices[a0:a1],Qm.data[a0:a1]))
    assert q1>0 and q2>0 and q3>0
    return q1,q2,q3
# Exact finite-degree R78 Chebyshev compression (d=6,r=3), common B^2=100.
dpol=6;rr=3;B2=100
bk=lambda k:sum(Q((1 if k==0 else 2)*comb(2*j,j+k),j*4**j) for j in range(max(1,k),dpol+1))
def action_part(L,m):
    q1,q2,q3=trace_moments(L,m)
    den=B2*scale**2
    t1=dim-Q(2*q1,den)
    t2=dim-Q(4*q1,den)+Q(4*q2,den**2)
    t3=dim-Q(6*q1,den)+Q(12*q2,den**2)-Q(8*q3,den**3)
    # -1/4 complex trace = -1/8 realified trace; constant cancels.
    return -Q(1,8)*sum(bk(k)*v for k,v in enumerate([dim,t1,2*t2-dim,4*t3-3*t1]))
base={x:-1 for x in pts}
def odd_profile(t):
    m=base.copy();x=(t,0,0,0);y=refl(x);assert x!=y
    m[x]+=1;m[y]-=1
    return m
orig0=action_part(U,base);edit0=action_part(U2,base)
far=odd_profile(9); near=odd_profile(0)
delta0=edit0-orig0
dfar=action_part(U2,far)-action_part(U,far)
dnear=action_part(U2,near)-action_part(U,near)
assert delta0==dfar
assert dnear!=delta0 # Nontrivial local profile/edit response is present.
print(f'PASS {dim}x{dim} original all-AP realified Wilson integer stencil, {faces} positive exact SU2 plaquette gates, {swapped} genuine reflected link edits ({seam} AP-wrap edges); exact d=6,r=3 mixed action difference zero for deep separated mass profile but nonzero for near profile.')
