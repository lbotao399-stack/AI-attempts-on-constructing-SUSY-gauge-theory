#!/usr/bin/env python3
"""Independent mixed chronological/collision/paired-arc finite review.
Finite matrix controls only; not an analytic thermal path-bound proof."""
import sympy as S
R=S.Rational
I2=S.eye(2); I3=S.eye(3); I9=S.eye(9); I18=S.eye(18)
z=S.zeros(18)
kron=S.kronecker_product
def sum18(a): return sum(a,z)
def comm(a,b):return a*b-b*a
def eq(a,b):
    assert (a-b).applyfunc(S.simplify)==S.zeros(a.rows,a.cols)
L=[]
for a in range(3):
    d=S.zeros(3); d[(a+1)%3,(a+2)%3]=-1;d[(a+2)%3,(a+1)%3]=1;L.append(d)
G=[kron(kron(d,I3),I2) for d in L]
Q=[kron(kron(I3,d),I2) for d in L]
P=G  # a vector raw cut derivative under combined Gauss
sing=S.Matrix([int(i in (0,4,8)) for i in range(9)])
Pi1=sing*sing.T/3
Pi=kron(Pi1,I2)
K=kron(I9,S.diag(2,3))
A=kron(I9,S.Matrix([[1,2],[0,3]]))
B=kron(I9,S.Matrix([[2,1],[-1,0]]))
for g,q,p in zip(G,Q,P):
    eq(Pi*(g+q),z);eq((g+q)*Pi,z)
    for a in (A,B):
        eq(comm(g,a),z);eq(comm(q,a),z);eq(comm(p,a),z)
Ncouple=Nchrono=Nv=0
for i in range(1,4):
    # C couples site-one invariant spin sector to the disjoint kinetic 2-space.
    # It does not commute with either A or B and relative operators need not commute.
    H=S.Matrix([[3+i,R(i,3)],[R(i,3),4]])
    H2=S.Matrix([[2,R(i,4)],[R(i,4),3+i]])
    C=kron(Pi1,H)+kron(I9-Pi1,H2)
    H3=S.Matrix([[2+i,R(1,5)],[R(1,5),5]])
    D=kron(Pi1,H2)+kron(I9-Pi1,H3)
    Ci=C.inv()
    Cmark=A*C+C*B
    Dmark=A*D+D*B
    lo=sum18(p*C*g for p,g in zip(P,G))
    hi=sum18(g*C*p for p,g in zip(P,G))
    loq=sum18(p*C*q for p,q in zip(P,Q))
    hiq=sum18(q*C*p for p,q in zip(P,Q))
    lo_mark=sum18(p*Cmark*g for p,g in zip(P,G))
    hi_mark=sum18(g*Cmark*p for p,g in zip(P,G))
    eq(Pi*(lo+loq)*Pi,z);eq(Pi*(hi+hiq)*Pi,z)
    # Same central slice: complete exterior projection, literal U L/R legs.
    for side,first,second,raw in ((lo_mark,P,Q,loq),(hi_mark,Q,P,hiq)):
        eq(Pi*(side+sum18(u*Cmark*v for u,v in zip(first,second)))*Pi,z)
        literal=sum18(u*Cmark*v for u,v in zip(first,second))
        err=sum18(u*comm(C*v*Ci,A)*C for u,v in zip(first,second))
        eq(raw*Ci*Cmark-literal,err)
        rev_err=sum18(C*comm(B,Ci*u*C)*v for u,v in zip(first,second))
        # For reversed product: (A C+C B) C^-1 U C V - literal =
        # C [B, C^-1 U C] V.
        eq(Cmark*Ci*raw-literal,rev_err)
        Ncouple+=3
    # Adjacent central clocks; chronological derivatives later argument => -KD.
    raw_lo=sum18((-K*p)*C*(-K*g)*Dmark*K for p,g in zip(P,G))
    exact_lo=-K*loq*K*Dmark*K
    eq(Pi*raw_lo*Pi,Pi*exact_lo*Pi)
    raw_hi=sum18(K*Dmark*(-K*g)*C*(-K*p) for p,g in zip(P,G))
    exact_hi=-K*Dmark*K*hiq*K
    eq(Pi*raw_hi*Pi,Pi*exact_hi*Pi)
    Nchrono+=2
    # Raw curvature one-sided V exact, then R/I kinetic relative decomposition.
    V=sum18(q*(p-comm(p,C)*Ci) for q,p in zip(Q,P))
    eq(V*C,hiq);eq(C*V.conjugate().T,loq)
    VR=(A+B.conjugate().T)/2
    VI=(A-B.conjugate().T)/(2*S.I)
    eq(VR*C+C*VR.conjugate().T,(Cmark+Cmark.conjugate().T)/2)
    eq(VI*C+C*VI.conjugate().T,(Cmark-Cmark.conjugate().T)/(2*S.I))
    Nv+=4
# Pair and shifted endpoint check on actual ordered finite thermal arcs.
Narc=0
for N,u in ((4,S.I),(4,S.Integer(-1)),(4,-S.I),(6,S.Integer(-1)),(8,S.I),(8,S.Integer(-1))):
    # u is exp(-i clock). sin positive means -Im(u).
    lam=[S.Integer(5),S.Integer(3),S.Integer(1)]
    T=S.diag(*lam);Z=sum(x**N for x in lam)
    f=S.Matrix([[2,1+S.I,2*S.I],[1-S.I,3,2],[ -2*S.I,2,1]])
    g=S.Matrix([[1,2-S.I,1],[2+S.I,0,3*S.I],[1,-3*S.I,4]])
    assert f==f.conjugate().T and g==g.conjugate().T
    def c(A,B,t):
        return S.trace(T**(N-t)*A*T**t*B)/Z
    exact=S.expand(sum(u**t*c(f,g,t) for t in range(N)))
    if u==-1: zc=4;sin=0
    elif u==S.I: zc=2;sin=-1
    else: zc=2;sin=1
    pair=0; Df=0;Dg=0
    for a,b in ((0,1),(0,2),(1,2)):
        q=lam[b]/lam[a]
        den=(1-q)**2+q*zc
        s=f[a,b]*g[b,a]
        pair+=lam[a]**N/Z*(1-q**N)*(S.re(s)*(1-q*q)/den+S.im(s)*2*q*sin/den+S.I*S.im(s))
        w=lam[a]**N/Z*(1-q)*(1-q**(N-1))
        Df+=w*f[a,b]*f[b,a]
        Dg+=w*g[a,b]*g[b,a]
    assert S.simplify(exact-pair)==0
    assert S.simplify(Df-c(f,f,0)+c(f,f,1))==0
    assert S.simplify(Dg-c(g,g,0)+c(g,g,1))==0
    # In shifted +1 chronological sum, the genuine endpoint differs from the
    # naive cyclic identification by coefficient e^(iu)(c(N)-c(0)).
    sh=sum(u**t*c(f,g,t+1) for t in range(N))
    assert S.simplify(sh-u**(-1)*(exact+c(f,g,N)-c(f,g,0)))==0
    Narc+=4
print(f"PASS {Ncouple} literal mixed same-site shear/kinetic comparisons incl both ordered relative contact defects, {Nchrono} adjacent-clock chronological raw cut spectator comparisons, {Nv} raw one-sided and Hermitian kinetic decomposition controls, {Narc} paired spectra/first-difference/ordered-shift controls")
# Flip cross-contact with disjoint EVEN raw marks. Explicit CAR, no
# factorization of full site density or insertion of intermediary Gauss.
m=3;d=1<<m; Id=S.eye(d);zz=S.zeros(d)
cs=[]
for j in range(m):
    a=S.zeros(d)
    for k in range(d):
        if k>>j&1:a[k^(1<<j),k]=(-1)**sum((k>>l)&1 for l in range(j))
    cs.append(a)
c0,c1,c2=cs
bops=(c0,c0.T)
L0=Id+c1.T*c2+2*c2*c1
R0=2*Id+c2.T*c1+c1.T*c2.T
U0=c1.T*c2-c2.T*c1; V0=c1*c2-c2.T*c1.T  # disjoint even skew CAR
for b in bops:
    for a in (L0,R0,U0,V0,U0.T,V0.T):
        eq(comm(b,a),zz)
def cp(C):
    return sum((b*C*b.T for b in bops),zz)
Nflip=0
for i in range(1,4):
    # Positive parity-even but correlated across the Fock-mode support.
    J=Id+R(i,5)*c0.T*c1+R(1,7)*c2*c0
    C=J*J.T;Ci=C.inv()
    FX=cp(C)
    Sy=L0*C+C*R0
    joint=cp(Sy)
    eq(joint,L0*FX+FX*R0)
    err=sum((b*comm(C*b.T*Ci,L0)*C for b in bops),zz)
    eq(FX*Ci*Sy-joint,err)
    err2=sum((C*comm(R0,Ci*b*C)*b.T for b in bops),zz)
    eq(Sy*Ci*FX-joint,err2)
    Sx=U0*C*V0.T
    joint2=cp(Sx)
    eq(joint2,U0*FX*V0.T)
    err3=sum((b*comm(C*b.T*Ci,U0)*C*V0.T for b in bops),zz)
    eq(FX*Ci*Sx-joint2,err3)
    # Reverse ordinary product error is U [C V* C^-1,b] C b*.
    err4=sum((U0*comm(C*V0.T*Ci,b)*C*b.T for b in bops),zz)
    eq(Sx*Ci*FX-joint2,err4)
    Nflip+=6
print(f"PASS {Nflip} literal flip/kinetic and flip/two-sided even cross-contact comparisons, both chronological orders, non-factorized CAR fixture")
