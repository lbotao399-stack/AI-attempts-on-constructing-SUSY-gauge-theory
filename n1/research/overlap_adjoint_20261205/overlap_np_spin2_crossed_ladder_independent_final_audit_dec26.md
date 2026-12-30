# Final independent crossed ladder diagonal Gram audit: exact two-loop scalar reduction, one-loop X-space coefficient
26 December 2026 UTC. independent reviewer. ACCEPT named ordinary MS perturbative benchmark and stated factorization-scheme conversion after independently reconciling evanescent angular projection. This is not the actual selected lattice hierarchy's relative o(a) theorem. No grade or repo writes.

## Independent Wick and finite pieces
Earlier np-spin2-one-loop-Gram-independent-reduction-dec27.md proves exact O2O0/O1O1 vanishing, quartic count and coefficient, and six-term source cubic contraction. 947local replay accepted the cubic independently. Quartic/T=(5/3) C_A a[1/ε+2ℓ−31/60], mixed/T=−C_A a[1/ε+2ℓ+1], self/T=2C_A a[1/ε+2ℓ+5/6] from Grozin hep-ph/0508242 Eq4.27, including one adjoint Majorana. Here d=4−2ε,a=g²/(16π²),ℓ=ln(μt e^γ/2), exact tree T=128 d_A α²(α+1)² C² (m·x)^4/(x²)^(2α+4), α=1−ε,C=Γα/(4π^{d/2}).

## Corrected angular contraction (important genuine finite error caught)
Null physical polarization U,W,V with U·W=2 and all other mutual/self dot products zero. Choose P²=1,U·P=W·P=0,V·P=i. Vertex H=i2Q, Q=V C+U D+W E+K F, K=k+l. Let v=V·k,z=V·l, v0=i, p_k=U·k,q_k=W·k, p_l,q_l similarly. Then A=z q_k−v q_l, B=v p_l−z p_k,C=A p_k+B q_l,D=−v A,E=−z B,F=vz. Q′ uses k′=P−k,l′=P−l. Exact contraction
Q·Q′=−2v0² z(z−v0)p_kq_k−2v0²(vv0−2vz+v0z)p_kq_l+2vv0²(v0−v)p_lq_l+vz(v0−v)(v0−z)[2P·(k+l)−(k+l)^2].
The earlier preliminary note accidentally used p_kq_k→K−b_k², p_lq_l→L−b_l², p_kq_l→M−b_k b_l when conditioning on b=e3·k or l. In dimension d this is WRONG by factor 2/(d−2), since the remaining transverse subspace is d−2 dimensional, only two directions projected. Correct all three substitutions with 2/(d−2). This correction is invisible at d=4 and to the final leading UV pole but essential finite term: preliminary single-pole differed by +2/3 for H·H′, causing +10 C_A a in position finite coefficient. Full independent 947local Gram pairing correctly included this factor. After correction their full angular polynomial and mine coincide exactly at symbolic d. This is a meaningful independent cross-check, not fitting the expected UV pole.

Remaining sphere moment recurrence pairs copies of b_k,b_l with Gram K,L,M using denominators (d−1)(d+1)…. Reexpress in five squared distances a=k²,b=(P−k)²,c=l²,h=(P−l)²,e=(k−l)². Correct polynomial denominator 16(d−2)(d−1)(d+1), 130 monomials. Sole all-five unit-index integral finite at ε=0. Lorentz tensor uniqueness in exact d: four m factors are null and orthogonal to n,n′, so they all contract with P; each source invariant under n→n+c m removes residual n·P. Thus (m·P)^4(n·n′)^2 is the only tensor, even before ε→0; no hidden evanescent external tensor from metric contractions. P^4 times finite five-master is contact at ε=0, and its inverse FT at nonzero x is O(ε).

## Independent scalar Schwinger reduction
I used direct angular and radial Γ integrals rather than the other lane's rational scalar-master reductions. If central propagator is absent and either outer loop missing an arm, scaleless; otherwise integrate inner k bubble [k²(P−k)²] with numerator (k−l)^{2n}. If central present and a side missing one arm, reflect/swap to k²(k−l)² with numerator (P−k)^{2n}; if neither arm on a side, scaleless. Shift k=q+x l (or q+xP if central absent), Δ=x(1−x)l² (or P²). Expand ((Q−q)^2)^n by factors (Q²)^a(q²)^b(−2Q·q)^{2j}. Angular (Q·q)^{2j}=(Q²)^j(q²)^j(1/2)_j/(d/2)_j. Radial gamma factor upon dividing by (4π)^−d/2 is Γ(d/2+b+j)Γ(2−d/2−b−j)/Γ(d/2) × Δ^(d/2+b+j−2). Expand (Q²)^{a+j}, integrate each x monomial by Beta. Outer standard scalar bubble Γ(A+B−d/2)Γ(d/2−A)Γ(d/2−B)/[Γ(A)Γ(B)Γ(d−A−B)]. No sign ambiguity and no approximate tensor truncation. Exact Laurent reduction generates 111 nonzero tensor expansion terms with at most double poles. Output:
- Q·Q′ central absent group: (41/180)/ε²+(589/675−41γ/90)/ε.
- Q·Q′ central present reducible: (−1/12)/ε²+(−129/400+γ/6)/ε.
- total Q·Q′: (13/90)/ε²+(5941/10800−13γ/45)/ε.
- multiply −4 for H·H′: N=−26/(45ε²)+(−5941/2700+52γ/45)/ε+O(1).
Independently matches 947local's rational-master reduction exactly. Exact code below is a self-contained rational replay and assertions.

## Fourier inverse and renormalization
General projected momentum ladder with measure (2π)^−d per loop:
Wlad(P)=2 g² μbar^{2ε} C_A d_A (4π)^−d (m·P)^4 (P²)^−2ε N.
Inverse FT via Riesz of (P²)^−2ε and four ∂_m derivatives; m²=0, β=d/2−2ε=2−3ε. Divide by exact d-dimensional tree at nonzero r. Ratio after factoring a C_A is N π^ε Γ(6−3ε)/(4 Γ(2ε)Γ(3−ε)^2) (μt)^{2ε}(e^γ/4π)^ε. Expand prefactor 15ε[1+ε(2ℓ+2γ−77/20)] (−3H5+2H2=−77/20). Therefore Wlad/T=a C_A[−26/(3ε)−52ℓ/3+13/36]. The pole agrees separately with operator anomalous dimension; the finite part follows from exact angular and radial algebra, not pole fitting. Combining all graphs gives bare −6/ε−12ℓ+1/6. Two endpoints of O_MS=(1+3 C_A a/ε)O_B cancel the pole. Nonzero-separated normalized ordinary MS spin-two Gram
G_O^MS/G_O^0=1+C_A a(1/6−12ℓ)+O(a²).
No finite local P^4 counterterm affects the result or disjoint OS profile smearing.

## Scalar normalization and scheme slope
Primary Chetyrkin–Maier arXiv:1010.1145 equations (39),(40) explicitly gives fundamental SU3 square-root scalar conversion 1+(α_s/π)/3. Normalized relative one-loop scalar G^MS/G0 contains only C_F color (one open-line gauge correction), so replace fundamental C_F=4/3 by adjoint C_A; Majorana/Weyl overall Wick multiplicity cancels, yielding cφ^MS=2C_A. Massless chirality forbids disconnected one-insertion scalar loops. Named chiral-restored scalar convention (not arbitrary γ5 evanescent prescription). Harlander hep-ph/0607240 Eq22 m_DR=(1−C_A a)m_MS; inverse mass-spurion scalar φ_DR=(1+C_A a)φ_MS ⇒ cφ^DR=4C_A. Eq20 directly gives γ_m^DR=6C_A a+24C_A²a² in SUSY limit (sum 3/4 times α_s²/π² for d/d lnμ², convert to μ and a gives 24). Accordingly γφ^DR=−6C_A a−24C_A²a². Earlier exact DRED helicity-two factorization conversion O_DR=(1−C_A a/3)O_MS ⇒ c_O^DR=−C_A/2, γ_O^DR=6C_A a+12C_A²a². Canonical ratio κ/r_A slope −8 C_A/3 in MS and −2 C_A in DR. Point X-space normalizing both diagonal Grams subtracts half sum of c coefficients. Thus exact same named physical point perturbative slope in both:
MS: −8/3−(1/6+2)/2=−15/4;
DR: −2−(−1/2+4)/2=−15/4, times C_A.
For κ alone, canonical MS coefficient of κ/a_MS is +2C_A/3; subtract c_O^MS/2 gives +7C_A/12. Reexpress a_DR=a_MS+(C_A/3)a_MS² gives +C_A/4, identical to DR canonical zero relative a times Gram shift −c_O^DR/2. This requires Ward-action normalized q,J RG invariant and the declared composite/coupling conversion; it does not make a claim about arbitrary physical witness coupling a_*, nor about nonperturbative transseries or actual finite relative matching of lattice profiles. Distinct fixed OS profiles shift log-weighted finite constants; weak-order uniformity for actual hierarchy remains open.

## Independent executable exact replay
```python

import sympy as S
from functools import lru_cache
bk,bl,K,L,M,k4,l4,kk,ll,kl,d=S.symbols('bk bl K L M k4 l4 kk ll kl d')
v=bk+S.I*k4; z=bl+S.I*l4; v0=S.I
# Q=Hreal/2; H(z) dot H(w)=-4*Q dot Qp.
f=2/(d-2)
N= -2*v0**2*z*(-v0+z)*f*(K-bk**2) -2*v0**2*(v*v0-2*v*z+v0*z)*f*(M-bk*bl)+2*v*v0**2*(-v+v0)*f*(L-bl**2)-v*z*(-v+v0)*(-v0+z)*(2*k4-kk-2*kl+2*l4-ll)
D=d-1
@lru_cache(None)
def pair(m,n):
 if m<0 or n<0:return 0
 if m+n==0:return S.Integer(1)
 if m:
  return (m-1)*K*pair(m-2,n)+n*M*pair(m-1,n-1)
 return (n-1)*L*pair(0,n-2)
def avg(m,n):
 if (m+n)%2:return 0
 return pair(m,n)/S.prod(D+2*j for j in range((m+n)//2))
E=sum(c*avg(m,n) for (m,n),c in S.Poly(S.expand(N),bk,bl).terms())
a,b,c,h,e=S.symbols('a b c h e')
k=(1+a-b)/2;l=(1+c-h)/2;cross=(a+c-e)/2
E=S.cancel(E.subs({K:kk-k4**2,L:ll-l4**2,M:kl-k4*l4}).subs({kk:a,ll:c,kl:cross,k4:k,l4:l}))
num,den=S.fraction(E)
P=S.Poly(num,a,b,c,h,e)
# Input P²=1, a,b,c,h,e = k²,(P−k)²,l²,(P−l)²,(k−l)².
# Scalar p-integral indices = tuple(1-i for i in mon).

from math import factorial
ep=S.symbols('ep');dd=4-2*ep;D2=dd/2;g=S.EulerGamma
def gam(x):
 x=S.expand(x);n=int(x.subs(ep,0));m=S.Rational(x.coeff(ep))
 if n>=1:return 0,S.factorial(n-1),m*(S.harmonic(n-1)-g)
 assert m!=0
 k=-n
 return -1,(-1)**k/(S.factorial(k)*m),m*(S.harmonic(k)-g)
def ratio(nums,dens):
 p=0;c=1;d=0
 for s,L in [(1,nums),(-1,dens)]:
  for x in L:
   q,u,v=gam(x);p+=s*q;c*=u**s;d+=s*v
 return p,c,d
def mul(A,B):return A[0]+B[0],A[1]*B[1],A[2]+B[2]
def bubble(a,b):
 for u in (a,b):
  u=S.expand(u)
  if u.is_integer and u<=0:return None
 return ratio([a+b-D2,D2-a,D2-b],[a,b,2*D2-a-b])
def rational_ratio(x):
 x=S.cancel(x);p=x.subs(ep,0)
 assert p!=0
 return 0,p,S.diff(x,ep).subs(ep,0)/p
def inner_terms(n,mode):
 for b0 in range(n+1):
  for j in range((n-b0)//2+1):
   a0=n-b0-2*j;r=a0+j
   fac=S.Rational(factorial(n),factorial(a0)*factorial(b0)*factorial(2*j))*4**j*S.rf(S.Rational(1,2),j)*S.rf(D2+j,b0)
   lam=D2+b0+j-2
   for i in range(r+1):
    for jh in range(r-i+1):
     j0=r-i-jh
     f2=fac*S.Rational(factorial(r),factorial(i)*factorial(jh)*factorial(j0))
     if mode:
      f2*=(-1)**i;xp=i+jh;yp=i+j0;sc=lam+i;sh=jh
     else:
      f2*=(-1)**j0;xp=jh+j0;yp=i+j0;sc=i;sh=jh
     bet=ratio([-lam,lam+xp+1,lam+yp+1],[2*lam+xp+yp+2])
     yield sc,sh,mul(rational_ratio(f2),bet)
def reduce(idx):
 a,b,c,h,e=idx
 if e<=0:
  if a!=1 or b!=1 or c!=1 or h!=1:return []
  out=[]
  for sc,sh,coef in inner_terms(-e,False):
   bub=bubble(c-sc,h-sh)
   if bub:out.append(mul(coef,bub))
  return out
 assert e==1
 if (a,b,c,h)==(1,1,1,1):return []
 if a==b==1:a,b,c,h=c,h,a,b
 if a!=1 and b==1:a,b,c,h=b,a,h,c
 if a!=1 or b>0:return []
 out=[]
 for sc,sh,coef in inner_terms(-b,True):
  bub=bubble(c-sc,h-sh)
  if bub:out.append(mul(coef,bub))
 return out
A=B=S.Integer(0);groups={0:[S.Integer(0),S.Integer(0)],1:[S.Integer(0),S.Integer(0)]};count=0
for mon,coef in P.terms():
 idx=tuple(1-i for i in mon)
 r=S.cancel((coef/den).subs(d,dd))
 lead=r.subs(ep,0);shift=0
 while lead==0:r=S.cancel(r/ep);shift+=1;lead=r.subs(ep,0)
 C=(shift,lead,S.diff(r,ep).subs(ep,0)/lead)
 for t in reduce(idx):
  p,c1,d1=mul(C,t);count+=1
  grp=groups[int(idx[-1]==1)]
  if p==-2:A+=c1;B+=c1*d1;grp[0]+=c1;grp[1]+=c1*d1
  elif p==-1:B+=c1;grp[1]+=c1
  else:assert p>=0
print('terms',count,'polynomial',len(P.terms()),'den',S.factor(den))
print('Q.Q residues',S.simplify(A),S.simplify(B));print('H.H residues',S.simplify(-4*A),S.simplify(-4*B))
print('groups',{k:[S.simplify(x) for x in v] for k,v in groups.items()})
assert S.simplify(A-S.Rational(13,90))==0
assert S.simplify(-4*B-(-S.Rational(5941,2700)+52*g/45))==0
```
