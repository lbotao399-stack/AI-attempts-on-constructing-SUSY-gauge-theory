#!/usr/bin/env python3
"""Independent exact finite algebra for the literal mixed electric–magnetic
gauge source, including signs and its own disjoint/near-contact bookkeeping.
No claim of a finite proof of the analytic source estimate."""
from fractions import Fraction as F
from random import Random
from itertools import product
import sympy as S
rng=Random(117704)
one=(F(1),F(0),F(0),F(0));zero=(F(0),)*4
def qmul(a,b):
    x,u,v,w=a;y,p,q,r=b
    return (x*y-u*p-v*q-w*r,x*p+u*y+v*r-w*q,
            x*q-u*r+v*y+w*p,x*r+u*q-v*p+w*y)
def qi(q):return (q[0],-q[1],-q[2],-q[3])
def qm(*qs):
    r=one
    for q in qs:r=qmul(r,q)
    return r
def neg(a):return tuple(-x for x in a)
def qa(*qs):return tuple(sum(v) for v in zip(*qs))
def T(a):return tuple(F(int(k==a+1),2) for k in range(4))
def uq():
    v=[F(rng.randint(-4,4),rng.randint(1,5)) for _ in range(3)]
    n=sum(x*x for x in v);z=1+n
    return ((1-n)/z,*(2*x/z for x in v))
def shift(x,d,s=1):
    y=list(x);y[d]+=s;return tuple(y)
def orient(mu,nu):
    p=mu+1;q=nu+1
    return ((p,q,-p,-q),(q,-p,-q,p),(-p,-q,p,q),(-q,p,q,-p))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def field(p,mu,nu,link):
    return tuple(sum(path(p,steps,link)[a+1]/2 for steps in orient(mu,nu))
                 for a in range(3))
def path(x,steps,L):
    qs=[]
    for s in steps:
        d=abs(s)-1;y=shift(x,d,1 if s>0 else -1)
        qs.append(L(x,d) if s>0 else qi(L(y,d)));x=y
    return qm(*qs)
def path_der(x,steps,L,e,a,left):
    qs=[];dqs=[]
    for s in steps:
        d=abs(s)-1;y=shift(x,d,1 if s>0 else -1)
        edge=(x,d) if s>0 else (y,d)
        q=L(*edge)
        dq=(qm(T(a),q) if left else qm(q,T(a))) if edge==e else zero
        if s<0:
            dq=neg(qm(qi(q),dq,qi(q)));q=qi(q)
        qs.append(q);dqs.append(dq);x=y
    return qa(*(qm(*qs[:i],dqs[i],*qs[i+1:]) for i in range(len(qs))))
geom=derivs=frames=nonzero_div=0; center=(0,0,0,0);tau=3
for _ in range(20):
    links={};gauges={}
    def L(x,d):
        if d==tau:return one
        if (x,d) not in links:links[x,d]=uq()
        return links[x,d]
    def G(x):
        if x not in gauges:gauges[x]=uq()
        return gauges[x]
    def physical(x,d):return qm(G(x),L(x,d),qi(G(shift(x,d))))
    beta=F(rng.randint(1,30),rng.randint(1,6))
    for s in range(3):
        div=F(0)
        Penergy=F(0);raw=F(0);actual=F(0)
        for i in range(3):
            if i==s:continue
            M=field(center,s,i,L);E=field(center,tau,i,L)
            Mphys=field(center,s,i,physical);Ephys=field(center,tau,i,physical)
            assert qa(*[(F(0),*M)])==(F(0),*M)
            assert qm(G(center),(F(0),*M),qi(G(center)))==(F(0),*Mphys)
            assert qm(G(center),(F(0),*E),qi(G(center)))==(F(0),*Ephys)
            assert dot(M,E)==dot(Mphys,Ephys);frames+=3
            mark=[F(0)]*3
            for side in (-1,0):
                g0=shift(center,tau,side);h0=shift(center,tau,side+1)
                g1=shift(g0,i,-1);h1=shift(h0,i,-1)
                g=L(g0,i);h=L(h0,i);qin=qm(qi(L(g1,i)),L(h1,i))
                qout=qm(h,qi(g))
                for a in range(3):
                    dout=qm(T(a),qout)[0]
                    din=qm(qin,T(a))[0]
                    assert -dout==qout[a+1]/2 and -din==qin[a+1]/2
                    # Actual log derivative beta*D_later t, identical both cuts.
                    mark[a]+=beta*(dout+din);derivs+=2
            assert tuple(-v/beta for v in mark)==E;geom+=1
            Penergy-=dot(mark,M)/4;raw+=beta*dot(E,M)/4
            actual+=beta*dot(Ephys,Mphys)/4
            # The literal derivative composition P M generally has a nonzero
            # divergence: compute it on the original spatial four-clover.
            for a in range(3):
                for e,left in (((center,i),True),((shift(center,i,-1),i),False)):
                    div+=sum(path_der(center,steps,L,e,a,left)[a+1]/2
                             for steps in orient(s,i))
        assert Penergy==raw==actual
        if div:nonzero_div+=1
assert nonzero_div>0

# Nonfactorized exact matrix test, two disjoint raw anchor factors with K
# commuting each skew P but not each M. C=JJ* commutes both gauge-scalar M.
I=S.I; e=S.eye(3)
P=S.Matrix([[0,1,0],[-1,0,0],[0,0,0]])
M=S.Matrix([[0,0,1],[0,2,0],[1,0,0]])
Px=S.kronecker_product(P,e);Py=S.kronecker_product(e,P)
Mx=S.kronecker_product(M,e);My=S.kronecker_product(e,M)
Kh=S.kronecker_product(S.diag(1,1,2),S.diag(2,2,3));K=Kh*Kh
I9=S.eye(9)
def comm(A,B):return A*B-B*A
for D in (Px,Py):assert comm(D,K)==S.zeros(9)
assert comm(K,Mx)!=S.zeros(9)
adj=lambda A:A.conjugate().T
placements=joins=bridge=thermal=0
for n in (2,3,4,5):
    J=n*I9+Mx/3+My/4+Mx*My/5
    C=J*adj(J)
    assert comm(C,Mx)==S.zeros(9) and comm(C,My)==S.zeros(9)
    X=Kh*C*Kh;Tmat=adj(J)*K*J;Y=adj(J)*Kh
    Vx=Px*Mx;Vy=Py*My
    Ws=[I*Vx/4,I*Vy/4]
    Lx=(Px*Mx*C+Mx*C*Px)/4;Ly=(Py*My*C+My*C*Py)/4
    for P0,M0,V,L in ((Px,Mx,Vx,Lx),(Py,My,Vy,Ly)):
        assert L==(V*C-C*adj(V))/4 and adj(L)==-L
        assert (M0*P0*C-C*adj(M0*P0))/4!=L
        placements+=1
    W,V=Ws
    a=J.inv()*W*J;b=J.inv()*V*J
    H=a+adj(a);Grel=b+adj(b)
    assert H==J.inv()*(I*Lx)*adj(J).inv()
    assert Grel==J.inv()*(I*Ly)*adj(J).inv()
    assert adj(H)==H and adj(Grel)==Grel
    B=Kh*W*Kh.inv()
    assert adj(Y)*a==B*adj(Y);bridge+=3
    jet=W*V*C+W*C*adj(V)+V*C*adj(W)+C*adj(V)*adj(W)
    rel=J.inv()*jet*adj(J).inv()
    assert rel-H*Grel==comm(b,adj(a));joins+=1
    # Both adjacent sites' spatial M factors may be held in nonfactorized
    # independent densities C_t,C_{t+1}; all 4 placement choices are retained.
    J2=(n+1)*I9+Mx/5-My/3+Mx*My/7
    D=J2*adj(J2)
    past_x=Px*Mx*C;future_x=Mx*C*Px
    past_y=Py*My*D;future_y=My*D*Py
    assert future_x*K*past_y==Mx*C*K*(Px*Py*My*D)
    assert (past_x+future_x)*K*(past_y+future_y)==sum(
        (A*K*L for A in (past_x,future_x) for L in (past_y,future_y)),S.zeros(9))
    joins+=2
    for Nt in (4,6):
        Z=S.trace(Tmat**Nt)
        moment=lambda A,P0:S.trace(P0**Nt*A)/Z
        # π hard paired-arc difference bound, exact finite common basis.
        c=sum((-1)**t*S.trace(Tmat**(Nt-t)*H*Tmat**t*H)/Z for t in range(Nt))
        price=moment(comm(B,adj(B)),X)-moment(comm(a,adj(a)),Tmat)
        assert S.im(c)==S.im(price)==0 and 0<=c<=2*price
        assert sum((-1)**t*S.trace(Tmat**(Nt-t)*(-I*H)*Tmat**t*(-I*H))/Z
                   for t in range(Nt))==-c
        thermal+=1

# Exact physical common-cell averaging Fourier phase on a periodic 4^4
# label lattice; no artificial inverse half-translation.
grid=list(product(range(4),repeat=4))
data={x:rng.randint(-5,5) for x in grid}
corners=list(product((0,1),repeat=4))
def shiftp(x,c):return tuple((a+b)%4 for a,b in zip(x,c))
avg={x:sum(data[shiftp(x,c)] for c in corners)/16 for x in grid}
def phase(x,k):return (1,1j,-1,-1j)[sum(a*b for a,b in zip(x,k))%4]
phasechecks=0
for k in grid:
    before=sum(data[x]*phase(x,k).conjugate() for x in grid)
    after=sum(avg[x]*phase(x,k).conjugate() for x in grid)
    h=1
    for ki in k:h*= (1+(1,1j,-1,-1j)[ki])/2
    assert after==h*before and h.real**2+h.imag**2<=1
    phasechecks+=1
print(f"PASS {geom} genuine mixed clover side identities; {derivs} exact later-endpoint ratios; "
      f"{frames} gauge-frame/color contraction checks; {nonzero_div} nonzero literal composition-vs-multiplication controls; "
      f"{placements} skew placements, {joins} same/adjacent source products, {bridge} relative bridge identities, "
      f"{thermal} positive commutator/π-hard signed trace checks; {phasechecks} exact common-cell phase checks. Finite algebra only.")
