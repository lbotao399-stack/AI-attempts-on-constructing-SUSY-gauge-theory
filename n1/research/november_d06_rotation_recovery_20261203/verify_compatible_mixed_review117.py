#!/usr/bin/env python3
"""Independent exact affine Majorana coefficient and mixed Fourier checks.
Finite controls, not the analytic R78/CT comparison."""
import sympy as S
from itertools import product
R=S.Rational
# Exact compatible finite Majorana matrices: C=I_2 otimes epsilon,
# D=B otimes I_2, with real symmetric noncommuting source matrices.
eps=S.Matrix([[0,1],[-1,0]])
I2=S.eye(2);I4=S.eye(4);C=S.kronecker_product(I2,eps)
def pf4(X):
    assert X.T==-X
    return X[0,1]*X[2,3]-X[0,2]*X[1,3]+X[0,3]*X[1,2]
def pf(D):
    return pf4(C*D)
def m(B):return S.kronecker_product(B,I2)
def mean(xs,ws):return S.simplify(sum(a*w for a,w in zip(xs,ws))/sum(ws))
t,s=S.symbols("t s")
Ngood=Nbad=Ncross=0
for repeat in range(1,5):
    Bg=[];Ag=[];Hg=[];gg=[];gweights=[]
    for k in range(4):
        B=S.Matrix([[2+k,R(k+repeat,9)],[R(k+repeat,9),4+repeat]])
        A=S.Matrix([[1+k,R(1+k,4)],[R(1+k,4),2]])
        H=S.Matrix([[2,R(2-repeat,7)],[R(2-repeat,7),1+k]])
        Bg.append(B);Ag.append(A);Hg.append(H);gg.append(R(k-repeat,3));gweights.append(R(k+1,5))
    D=[m(x) for x in Bg];J=[m(x) for x in Ag];K=[m(x) for x in Hg]
    w=[a*pf(b) for a,b in zip(gweights,D)]
    assert all(x>0 for x in w)
    for AA,BB in ((J,K),(J,J),(K,K)):
        F=[];G=[];L=[];p0=[];p1=[];p2=[];p12=[]
        for d,j,k in zip(D,AA,BB):
            assert all(C.inv()*q.T*C==q and q.conjugate().T==q for q in (d,j,k))
            P=S.expand(pf(d+t*j+s*k))
            a=P.subs({t:0,s:0})
            f=S.diff(P,t).subs({t:0,s:0})
            g=S.diff(P,s).subs({t:0,s:0})
            c=S.diff(P,t,s).subs({t:0,s:0})
            tr1=S.trace(d.inv()*j)/2
            tr2=S.trace(d.inv()*k)/2
            loop=-S.trace(d.inv()*j*d.inv()*k)/2
            assert f/a==tr1 and g/a==tr2 and c/a==tr1*tr2+loop
            F.append(tr1);G.append(tr2);L.append(loop)
            p0.append(a);p1.append(f);p2.append(g);p12.append(c)
            Ngood+=1
        z=sum(a*b for a,b in zip(gweights,p0))
        z1=sum(a*b for a,b in zip(gweights,p1)); z2=sum(a*b for a,b in zip(gweights,p2)); z12=sum(a*b for a,b in zip(gweights,p12))
        literal=z12/z-z1*z2/z**2
        cond=mean([a*b for a,b in zip(F,G)],w)-mean(F,w)*mean(G,w)
        assert literal==cond+mean(L,w)
        # Actual bounded gauge source exp(s*g), no D source in that direction.
        z2g=sum(a*b*c for a,b,c in zip(gweights,p0,gg))
        z12g=sum(a*b*c for a,b,c in zip(gweights,p1,gg))
        litg=z12g/z-z1*z2g/z**2
        assert litg==mean([a*b for a,b in zip(F,gg)],w)-mean(F,w)*mean(gg,w)
        Ncross+=2
# Zero held Pfaffian: literal independent affine coefficient remains nonzero;
# no divided formula is invoked on that event (comass comparison needed).
D0=m(S.zeros(2));A=m(S.diag(1,0));B=m(S.diag(0,1))
assert pf(D0)==0
assert S.diff(pf(D0+t*A+s*B),t,s).subs({t:0,s:0})==1
Nbad+=1
# A positive translation-invariant gauge law over an orbit on Nt=4, Nx=4,
# with real local marks and a finite onsite direct loop.  Use exact roots
# of unity; conditional Fourier matrix is PSD and the literal total covariance
# can be nonpositive due to the loop, hence one must split it.
nt=nx=4;sites=list(product(range(nt),range(nx)));V=len(sites)
baseA={(t,x):R((3*t+2*x+t*x)%7-3,5) for t,x in sites}
baseB={(t,x):R((2*t+3*x+2*t*x)%9-4,7) for t,x in sites}
def sh(a,x):return ((a[0]+x[0])%nt,(a[1]+x[1])%nx)
def centered(a):
    mu=sum(a.values())/V
    return {k:v-mu for k,v in a.items()}
baseA=centered(baseA);baseB=centered(baseB)
def cov(A,B,h):
    return sum(A[a]*B[sh(a,h)] for a in sites)/V
def fourier(A,B,u,p):
    return S.expand(sum(S.I**(-(u*h[0]+p*h[1]))*cov(A,B,h) for h in sites))
lAA=R(-5);lAB=R(-1,2);lBB=R(-3) # constant onsite loop, negative literal diagonals possible
NFour=Nprice=0;negative=False
for u,p in sites:
    aa=fourier(baseA,baseA,u,p);bb=fourier(baseB,baseB,u,p);ab=fourier(baseA,baseB,u,p)
    ba=fourier(baseB,baseA,u,p)
    assert S.im(aa)==S.im(bb)==0 and aa>=0 and bb>=0 and ab==S.conjugate(ba)
    assert S.simplify(aa*bb-ab*S.conjugate(ab))>=0
    oa=aa+lAA;ob=bb+lBB;oc=ab+lAB
    if oa<0 or ob<0:negative=True
    assert aa<=abs(oa)+abs(lAA) and bb<=abs(ob)+abs(lBB)
    assert S.simplify((S.Abs(ab))**2)<=S.simplify(aa*bb)
    NFour+=3;Nprice+=2
assert negative
# Independent charge/gamma5 compatibility of original E14 split and curvature
# generator derivative. Use actual 4-spin, three real adjoint colors, noncommuting
# rational rotations on a short AP stored-link clock and spatial sequence.
I4=S.eye(4);I3=S.eye(3);I=S.I;z2=S.zeros(2)
sig=[S.Matrix([[0,1],[1,0]]),S.Matrix([[0,-I],[I,0]]),S.diag(1,-1)]
g0=S.diag(1,1,-1,-1)
gs=[(z2.row_join(I*s)).col_join((-I*s).row_join(z2)) for s in sig]
g5=g0*gs[0]*gs[1]*gs[2]
Csp=z2.row_join(eps).col_join(eps.row_join(z2))
def kr(*args):return S.kronecker_product(*args)
# Two labeled spatial links, one per positive direction on a two-site ring.
# Source algebra test only, not the calendar's noncollapsed geometry.
U=S.Matrix([[R(3,5),R(-4,5),0],[R(4,5),R(3,5),0],[0,0,1]])
Vv=S.Matrix([[1,0,0],[0,R(5,13),R(-12,13)],[0,R(12,13),R(5,13)]])
T= S.zeros(6);T[:3,3:6]=U;T[3:6,:3]=-Vv  # actual labeled AP hop
f=S.diag(1,1,1,0,0,0)
CC=kr(Csp,S.eye(6));Cin=CC.inv();G5=kr(g5,S.eye(6));G0=kr(g0,S.eye(6))
def sharp(X):return Cin*X.T*CC
def compat(X):return sharp(X)==X and X.conjugate().T==G5*X*G5
Pp=(I4+g0)/2;Pm=(I4-g0)/2
H=kr(Pm,T)+kr(Pp,T.T);Hd=H.conjugate().T
Ncompat=0
for g in gs:
    B_s=-kr((I4-g)/2,f*T)+kr((I4+g)/2,T.T*f)
    assert sharp(B_s)==-B_s and B_s.conjugate().T==-G5*B_s*G5
    for Hop in (H,Hd):
        D=G0*Hop
        assert sharp(D)==-D and D.conjugate().T==-G5*D*G5
        assert compat(B_s*D+D*B_s)
        Ncompat+=1
    spatial=kr(I4,(T-T.T)/2)
    assert compat(B_s*spatial+spatial*B_s)
    Ncompat+=1
    # Derivative of actual link rotation in a real adjoint direction remains
    # compatible charge-selfadjoint and gamma5-Hermitian. Fixed real ξ contraction.
    gen=S.Matrix([[0,-1,0],[1,0,0],[0,0,0]])
    tdot=S.zeros(6);tdot[:3,3:6]=gen*U
    dD=-kr((I4-g)/2,tdot)-kr((I4+g)/2,tdot.T)
    assert compat(dD);Ncompat+=1
print(f"PASS {Ngood} exact affine Majorana log-Pf first/second derivative controls, {Ncross} normalized mixed/identical-label and gauge-only log-product checks, {Nbad} undivided zero-Pf literal coefficient witness, {NFour} translation-orbit conditional Fourier PSD checks, {Nprice} literal-loop diagonal absorption controls, {Ncompat} original spin/AP compatibility controls")
