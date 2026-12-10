#!/usr/bin/env python3
"""Independent exact half-offset mixed thermal spectra. Finite math only."""
from fractions import Fraction as F
from itertools import product
import sympy as S
I=S.I
# Use exact roots of unity in Q[w]/Phi_{2N}(w), w=e^{iπ/N}.
# This independently checks both arcs without trigonometric numerics.
w=S.symbols('w')
def cyc(N):
    m=S.Poly(S.cyclotomic_poly(2*N,w),w,domain=S.QQ)
    def reduce(x):
        return S.Poly(x,w,domain=S.QQ).rem(m).as_expr()
    def add(a,b):return reduce(a+b)
    def mul(a,b):return reduce(a*b)
    def poww(k):return reduce(w**(k%(2*N)))
    def inv(a):return S.invert(S.Poly(a,w,domain=S.QQ),m).as_expr()
    return reduce,add,mul,poww,inv

narc=nrewrite=ncancel=nnyq=0
for N in (4,6,8,10,12): # N even, so i belongs to this exact field
    red,add,mul,poww,inv=cyc(N)
    ii=poww(N//2);assert mul(ii,ii)==-1
    for k in range(1,N):
        e=poww(k);z=red(2-poww(2*k)-poww(-2*k))
        halfcos=red((poww(k)+poww(-k))/2)
        halfsin=mul(red((poww(k)-poww(-k))/2),-ii)
        for sq in [S.Rational(1,5),S.Rational(3,4),S.Rational(9,10),S.Rational(99,100),S.Rational(999,1000)]:
            q=sq*sq
            d=red((1-q)**2+q*z)
            for hr,hi in [(2,3),(0,1),(-3,0),(-1,-2)]:
                ss=red(hr+ii*hi);sc=red(hr-ii*hi)
                direct=0
                for t in range(N):
                    # q^(t+1/2) exactly sq^(2t+1).
                    coeff=red(ss*sq**(2*t+1)+sc*sq**(2*N-2*t-1))
                    direct=add(direct,mul(poww(-k*(2*t+1)),coeff))
                formula=mul(red((1-q**N)*2*sq*((1-q)*halfcos*hr+(1+q)*halfsin*hi)),inv(d))
                assert direct==formula
                narc+=1
                # tilde s=(1+q)/(2√q) s. Use the alternate local-R weights.
                rs=(1+q)/(2*sq)*hr;is_=(1+q)/(2*sq)*hi
                re=mul(red(4*q*(1-q)*halfcos/(1+q)),inv(d))
                im=mul(red(4*q*halfsin),inv(d))
                rewritten=red((1-q**N)*(mul(re,rs)+mul(im,is_)))
                assert rewritten==direct
                nrewrite+=1
                # exact commutator subtraction and residual.
                r1=mul(red(4*halfsin),inv(z))
                sub=mul(red(-4*halfsin*(1-q)**2),mul(inv(z),inv(d)))
                assert add(im,-r1)==sub
                residual=red((1-q**N)*(mul(re,rs)+mul(sub,is_)))
                comm=red((1-q**N)*mul(r1,is_))
                assert add(residual,comm)==direct
                ncancel+=1
                if k==N//2 and hr==0 and hi!=0:
                    assert direct!=0
                    nnyq+=1

# Equal transfer eigenvalues must cancel at every genuine nonzero bin.
nstatic=0
for N in (4,6,8,10,12):
    red,add,mul,poww,inv=cyc(N)
    for k in range(1,N):
        assert red(sum(poww(-k*(2*t+1)) for t in range(N)))==0
        nstatic+=1

# Actual local site/cut bridge on independent exact complex matrices.
# Construct positive X/T via Y=U X^(1/2), Y=J* K^(1/2), K with a
# degenerate raw two-mode block allowing a nontrivial commuting G.
I3=S.eye(3)
U=S.Matrix([[S.Rational(3,5),4*I/5,0],[4*I/5,S.Rational(3,5),0],[0,0,1]])
assert U.H*U==I3
Kh=S.diag(2,2,3);K=Kh*Kh
G=S.Matrix([[1,2+3*I,0],[2-3*I,-2,0],[0,0,4]])
assert G.H==G and G*K==K*G
nx=nD=ncomm=0
for lamsq in [(S.Rational(1),S.Rational(1,2),S.Rational(1,3)),
              (S.Rational(1),S.Rational(99,100),S.Rational(1,4)),
              (S.Rational(1),S.Rational(1),S.Rational(1,2))]:
    Xh=S.diag(*lamsq);X=Xh*Xh
    Y=U*Xh;J=Kh.inv()*Y.H;T=Y*Y.H
    C=J*J.H
    assert X==Kh*C*Kh and T==J.H*K*J
    a=J.inv()*G*J
    assert S.simplify(Y.H*a-G*Y.H)==S.zeros(3)
    R=(a+a.H)/2
    ab=U.H*a*U;Rb=U.H*R*U
    for i,j in product(range(3),repeat=2):
        fac=lamsq[j]/lamsq[i]
        assert S.simplify(ab[i,j]-fac*G[i,j])==0
        assert S.simplify(Rb[i,j]-(fac+1/fac)*G[i,j]/2)==0
        nx+=2
    Fmat=S.Matrix([[0,1+2*I,1-I],[1-2*I,3,-I],[1+I,I,2]])
    h=U*Fmat*U.H
    site=Y.H*h*Y
    assert S.simplify(site-Xh*Fmat*Xh)==S.zeros(3)
    for N in (4,6,8):
        lam=[r*r for r in lamsq];Z=sum(z**N for z in lam)
        weights=[z**N/Z for z in lam]
        # exact paired-arc commutator formula under T expectation, not X.
        expT=S.trace(T**N*(h*R-R*h))/Z
        rhs=0;wrong=0
        for i in range(3):
            for j in range(i+1,3):
                q=lam[j]/lam[i]
                rhs+=2*I*weights[i]*(1-q**N)*S.im(Fmat[i,j]*Rb[j,i])
                wrong+=2*I*weights[i]*(1-q**N)*S.im(Fmat[i,j]*G[j,i])
        assert S.simplify(expT-rhs)==0
        if lam[0]!=lam[1]:assert S.simplify(rhs-wrong)!=0
        ncomm+=1
        # D_H=c_HH(0)-c_HH(1) exact pair weights.
        for H,Hb in [(h,Fmat),(R,Rb)]:
            realD=S.trace(T**N*H*H-T**(N-1)*H*T*H)/Z
            formula=0
            for i in range(3):
                for j in range(i+1,3):
                    q=lam[j]/lam[i]
                    formula+=weights[i]*(1-q)*(1-q**(N-1))*S.expand(Hb[i,j]*S.conjugate(Hb[i,j]))
            assert S.simplify(formula-realD)==0 and S.simplify(realD)>=0
            nD+=1
        # Original site and cut neighboring literal trace at every t.
        for t in range(N):
            literal=S.trace(site*X**t*G*X**(N-1-t))/Z
            half=S.trace(X**(N-1-t)*Xh*Fmat*X**t*Xh*G)/Z
            assert S.simplify(literal-half)==0
            nx+=1
print(f"PASS {narc} exact cyclic complex half-clock pairs; {nrewrite} relative R coefficient rewrites; {ncancel} local commutator subtractions; {nnyq} nonvanishing Nyquist imaginary controls; {nstatic} equal-gap cancellations")
print(f"PASS {nx} actual finite complex eigenbridge and literal half-offset site/cut traces; {nD} first-difference pair weights; {ncomm} local R commutator and wrong-polar controls")
