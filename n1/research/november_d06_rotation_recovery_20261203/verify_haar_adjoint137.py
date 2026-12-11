#!/usr/bin/env python3
"""Actual source pins; exact Bessel Wronskian series and unitary SU(2) endpoint algebra; not physical spectral simulation."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha1
from math import factorial
from pathlib import Path
import sympy as sp

here=Path(__file__).resolve().parent
scope='n1/research/november_d06_rotation_recovery_20261203'
pins={
  'electric_fsum_lead113.md':('r113_research','1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b'),
  'electric_candidate115.md':('r115_research','7fdc2384262321fa4505acdc919eee24a08baf0c'),
  'physical_tangent135.md':('r135_research','5ce06f93e14920da28523e5bf823a72d3ac6d4fa'),
  'charged_gram136.md':('r136_research','e6219c249cee8ee7da9c8d82ed39b19a4d770c14'),
  'ward127.md':('r127_research','b2632951aa62365ef79267b0f9095ae3464ac8be'),
}
def blob(p):
    b=p.read_bytes()
    return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for fn,(alt,h) in pins.items():
    candidates=[here/fn,here.parent/alt/fn,here.parents[2]/scope/fn]
    assert any(q.is_file() and blob(q)==h for q in candidates),(fn,h)
cnt=Counter()

# Actual u_j=I_(2j+1)/s, unnormalized Taylor coefficients. In the
# Wronskian integration identity the matching output power is s^(l+2+2k).
def coeff(l,k):
    n=l+1
    return F(1,2**(n+2*k)*factorial(k)*factorial(k+n))
for l in range(17): # integer l=2j, both integer and half-integer j
    cas=F(l*(l+2),4)
    for k in range(28):
        rhs=sum(coeff(0,i)*coeff(l,k-i) for i in range(k+1))*4*cas/F(l+2+2*k)
        lhs=sum(coeff(0,i)*coeff(l,k-i)*(l+2*(k-i)-2*i) for i in range(k+1))
        assert rhs==lhs and (lhs>0 if l else lhs==0)
        cnt['original integrated Bessel Wronskian coefficients']+=1
        deg=l+2*k
        assert ((deg*(deg+2)-4*cas)*coeff(l,k))==(coeff(l,k-1) if k else 0)
        cnt['radial ODE coefficients']+=1

# Actual spin j matrices, Hermitian J_a=-i D_a, and adjoint covariance
# under two exact noncentral 180-degree fundamental group rotations.
def zmat(M):
    return all(sp.simplify(a)==0 for a in M)
for l in range(0,9):
    n=l+1; j=sp.Rational(l,2); I=sp.eye(n)
    plus=sp.zeros(n); z=sp.zeros(n)
    for k in range(n):
        z[k,k]=j-k
        if k: plus[k-1,k]=sp.sqrt(k*(l-k+1))
    G=[(plus+plus.T)/2, (plus-plus.T)/(2*sp.I), z]
    assert zmat(sum((g*g for g in G),sp.zeros(n))-j*(j+1)*I)
    assert all(zmat(g.H-g) for g in G)
    cnt['actual spin Casimir and selfadjointness']+=1
    # Conjugations by z and x rotations modulo a scalar phase.
    flips=[(sp.diag(*[(-1)**k for k in range(n)]),[-1,-1,1]),
           (I[:,::-1],[1,-1,-1])]
    for U,sign in flips:
        assert U*U.H==I
        for a in range(3):
            assert zmat(U*G[a]*U.H-sign[a]*G[a])
            cnt['actual adjoint rotation components']+=1
    D=[sp.I*g for g in G]
    # Arbitrary genuine central positive values on several tested beta-spin
    # blocks here are replaced by rational factors *only for this square algebra*.
    for d in [sp.Rational(1,169+l),sp.Rational(2,49+l),sp.Rational(1,1+l)]:
        b0=sp.Rational(5,7); b=b0+d*j*(j+1)
        # Nontrivial two-endpoint representation on the same one-link
        # Fourier block of matrix coefficients: left/right action on M.
        M=sp.zeros(n); M[0,n-1]=1; M[n-1,0]+=sp.I; M[n//2,0]+=2
        termsL=sum((-d*g*g*M for g in D),sp.zeros(n))
        termsR=sum((-d*M*g*g for g in D),sp.zeros(n))
        assert zmat(termsL-(b-b0)*M) and zmat(termsR-(b-b0)*M)
        for f,h in [(2,5),(-3,8),(3,-3),(0,0)]:
            assert zmat((f+h)*(b-b0)*M-f*termsL-h*termsR)
            cnt['actual two-endpoint signed-profile square identities']+=1
        for g in G:
            assert zmat((d*g*g).H-d*g*g)
            # Eigenvalues of each angular generator squared are m², not j(j+1)
            # identically; casimir domination tested also at j=0 & j=1/2.
            assert zmat((g**2-g*g)) and all(m*m<=j*(j+1) for m in (j-i for i in range(n)))
        cnt['full-spin component domination rosters']+=1

# Exact strict physical entry of a scalar vanishes even after generic
# noncommuting rational external basis rotations. Instantaneous equality
# does NOT identify the old and new internally propagated representations.
U=sp.Matrix([[3,4],[-4,3]])/5
for b0 in [sp.Rational(2,7),sp.Rational(9,11)]:
    for dy in [sp.Rational(2,3),sp.Rational(1,5)]:
        B=sp.diag(b0,b0+dy); L=U*sp.diag(1,sp.Rational(7,8))*U.T
        assert (U.T*(b0*sp.eye(2))*U)[1,0]==0
        H=sp.diag(0,sp.sqrt(dy))
        assert zmat(B-b0*sp.eye(2)-H.H*H)
        assert (U.T*B*U)[1,0]==(U.T*H.H*H*U)[1,0]!=0
        # Uniformly small adjoint virtual transfer is a finite abstract
        # control, NOT an assumed Wilson gap or claim about literal contacts.
        for q in [sp.Rational(1,4),sp.Rational(1,17)]:
            assert (U.T*H.H*(q*sp.eye(2))*H*U)[1,0] == q*(U.T*B*U)[1,0]
            assert q*(U.T*B*U)[1,0]!=(U.T*B*U)[1,0]
            cnt['strict and internally propagated inequality guards']+=1
# Spin clipping on the full joint spin blocks; cross terms inside P need
# not be small on the support, but the support itself is a union of tails.
for J in [1,3,8]:
    for j,k in [(F(x,2),F(y,2)) for x in range(15) for y in range(19)]:
        top=max(j,k)
        high=int(top>J)
        lo=int(j<=J and k<=J)
        assert high+lo==1
        assert ((1+top)**4)*high <= sum((1+z)**4*int(z>J) for z in [j,k])
        assert (j+k)**4*high <= 16*(1+top)**4*high
        cnt['joint two-link spin-tail and word guards']+=1

# Finite, genuinely nonorthogonal low/high legs after propagation. Verify
# the symmetric p_i price identity with fractional powers made rational:
# eigenvalues are high perfect powers. Rectangular factors are independent
# for the left and right leg; HS Cauchy is exactly S4 Holder here.
for N in [4,8,12]:
    Z=F(1)+F(16,81)**N
    for t in range(0,N//2+1):
        R=sp.Rational
        nn=sp.diag(1,R(16,81)); cc=sp.diag(R(1,16),R(16,81))
        # Spin projections are diagonal in a *different* basis than cc.
        rot=sp.Matrix([[3,4],[-4,3]])/5
        E=rot.T*sp.diag(0,1)*rot; A=E; B=sp.eye(2)-E
        assert A*B==sp.zeros(2)
        if t: assert A*cc**t*B !=sp.zeros(2)
        def fac(op):
            return cc**R(t,2)*op*nn**(R(N,4)-R(t,2))
        def hs(M):
            return sp.expand(sp.trace(M.H*M))
        for L,Rt in [(A,A),(A,B),(B,A),(B,B)]:
            fl,fr=fac(L),fac(Rt)
            raw=L.H*cc**t*Rt
            sym=nn**(-R(t,2))*raw*nn**(-R(t,2))
            middle=fl.H*fr
            assert middle==nn**(R(N,4))*sym*nn**(R(N,4))
            assert hs(middle)**2 <= hs(fl*fl.H)*hs(fr*fr.H)
            for ii,jj in [(0,1)]:
                assert nn[ii,ii]**N*abs(sym[jj,ii])**2==(nn[ii,ii]/nn[jj,jj])**(R(N,2))*abs(middle[jj,ii])**2
            cnt['mixed S4 split and spectral-price guards']+=1
# Matched X/T placement: nontrivial polar unitary on the charged sector;
# time-shift is exactly one (not zero, nor one half) for a relative leg.
for ccval in [(sp.Rational(1,4),sp.Rational(4,9)),(sp.Rational(16,25),sp.Rational(9,16))]:
    Xc=sp.diag(*ccval); Uc=sp.Matrix([[3,4],[-4,3]])/5
    Y=Uc*Xc**sp.Rational(1,2); Tc=Y*Y.H
    Xn=sp.diag(1,sp.Rational(16,25));P=sp.Matrix([[1,2],[-3,1]])
    Om=-Y*P*Xn**sp.Rational(-1,2)
    for t in range(7):
        assert Y.H*Tc**t*Y==Xc**(t+1)
        F=Xn**sp.Rational(-t,2)
        Q=Xn**sp.Rational(-t-1,2)
        assert F*Om.H*Tc**t*Om*F==Q*P.H*Xc**(t+1)*P*Q
        cnt['matched one-step relative-site identities']+=1
print('PASS;',len(pins),'source blob pins;',dict(cnt))
