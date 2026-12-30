# Exact crossed ladder and one-loop physical X-space MOM comparison (perturbative benchmark)
**Final status:** Sections 7–8 complete the same-family independent replay, superseding the preliminary pending language in earlier sections. Physical marked matching and different-family review remain open.

Dec 27. Read-only research. Independent 944math confirmed quartic, mixed and self-energy; both independent angular numerator derivations agree on topology, degree, count and constant. Full scalar finite cross-check pending. This is ordinary continuum MS with four-dimensional external null polarization and d-dimensional internal contractions, not actual nonperturbative lattice o(a) matching.

## 1. Mixed source sign replay
For G_x=A, G_y=B, use z derivatives and physical source derivatives A_m=−A', B_m=−B', prime ∂_m^z. D=m A_n−n A_m, E=m B_w−w B_m. Source L→mirror L' direct P=−2D'' (D=G(x−y)); remaining n A,m A,E cubic contraction integrates to −3 I'' with I=A²*B. Source A_n→mirror L' direct P_n=+2D' (since y derivative opposite x), color sign reverses; remaining D,m A,E contraction integrates to +2(1−c) I''' where c=α/[2(2α+1)], equivalent 944math notation −(3α+2)/(2α+1) I''' after swapping source color order. Include source factor2, two opposite identical letters, −S3, mirror double. The combined Wmix formula is C_A d_A[−48D''I''+16c_M D'I'''] where c_M=(3α+2)/(2α+1). Dividing T and exact convolution gives rational factor −1+ε and the scalar gamma product; final Wmix/T=− C_A a[1/ε+2ℓ+1], ℓ=ln(μt e^{γ_E}/2). This independently agrees 944math, so mixed sign and constant accepted.

## 2. Ladder angular reduction
Momentum variables k and q from x,y, k₂=P−k, q₂=−P−q. Normalize P²=1, m·P=1 by homogeneity, and shift n,n′ by multiples of m to set n·P=n′·P=0. Because both source F_nm are invariant under such shifts and polarization m null, n·n′=2 unchanged, and diagram covariant by tensor contractions, the exact d-dimensional external polynomial has unique form (m·P)^4 times homogeneous scalar. Indeed all four m factors have no mutual contractions and no contractions with n,n′, so must pair P. n,n′ residual invariants n·n′ or n·P,n′·P; shift invariance removes latter. This applies to this diagram itself, not only sum. Thus no omitted evanescent tensor structure contributes to the separation limit. Define D=m(n·k)−n(m·k), E=m(n′·q)−n′(m·q) and Hreal=2[(E·k)D−(D·q)E]+(D·E)(q−k). Fourier derivatives supply i³ at each vertex hence numerator −Hreal(k,q)·Hreal(k₂,q₂). Overall Wlad=2g² μbar^{2ε} C_A d_A times two-loop integral. The code below expands the numerator into 19 projection monomials of rank≤4 after writing m·k=P·k+m_perp·k. Conditional angular averages under O(d−1) use pair Gram matrices: all pairings indexed, entry (d−1)^{loops}; invert exact rational, contract polarization and momentum Gram products. Rank4 only 3 pairings (no high moment issue). Then substitute A=k², B=q², C=(P−k)²,F=(P+q)²,E=(k+q)² and scalar products. Result is 130 terms, degree ≤5, constant coefficient at d=4 −4/15. Equivalent 944math computation has Q=Hreal/2 and external m·P=i, numerator Q·Q′ constant 1/15, times −4 indeed −4/15.

## 3. Exact reduction of scalar topology
Set l=−q (so B=l²,F=(P−l)²,E=(k−l)²). Loop measure every loop 1/(2π)^d and factor (4π)^−d outside two loops. Reduced normalized integral J(a,b)=Γ(a+b−d/2)Γ(d/2−a)Γ(d/2−b)/[Γ(a)Γ(b)Γ(d−a−b)] at P²=1. Each monomial changes five exponents from 1 to ≤1. If E absent (index ≤0), a loop missing either arm is scaleless. Otherwise numerator E^n angular average (n=0,1,2); all nonconstant monomials in A,B,C,F kill one arm–hence scaleless, so evaluate constant by taking kp=lp=1/2, kt²=lt²=−1/4 and even projected angular moments. If E present and any pair of source arms both absent, scaleless. For exactly one k arm, use P-reflection and loop swap to put surviving A index=1, C index=−n. Integrate k by Feynman parameter t, shift k=u+t l, mass squared t(1−t)B. Numerator (P−u−tl)^{2n}, multinomial expansion counting j factors u² and 2h cross terms, remaining R² powers m=n−j−h. Angular moment of (u·R)^{2h}: (u² R²)^h(2h−1)!!/[d(d+2)..]. The output B^{−ε} polynomial(B,F); only F^0 survives the l integral because F exponent originally≤1 and nonpositive then scaleless even with noninteger B power. Set R²=(1−t)+tF−t(1−t)B and keep F^0. Expand powers, integrate beta, then standard J(b+ε−k,1). All shifts reduce to rational gamma recurrence around J11 and J(1+ε,1). Crucially the exponents include evanescent ε terms retained exactly, not d=4 numerator truncation. All five present is standard finite I5(4)=6ζ3, but its term is local contact at ε=0 after external P-degree restoration. Counts nonzero integral terms: 3 J11², 28 J11 J(1+ε,1), 1 I5. Exact rational sums:
A(ε)=−(2ε⁴−27ε³+97ε²−119ε+41)/[(ε−1)(2ε−5)(2ε−3)²],
B(ε)=4(115ε⁶−912ε⁵+2958ε⁴−4900ε³+4265ε²−1814ε+300)/[3(ε−1)(2ε−5)(2ε−3)(3ε−5)(3ε−4)(3ε−2)],
C(ε)=−2(ε−2)(ε−1)/[(2ε−5)(2ε−3)].
N=A J11²+B J11J(1+ε,1)+C I5. A=−41/45+104ε/675…, B=2/3−113ε/150…, C=−4/15+26ε/225…. J11=1/ε+2−γ_E+…, J(1+ε,1)=1/(2ε)+(3−γ_E)/2+…. Thus N=−26/(45 ε²)+(−5941/2700+52γ_E/45)/ε+O(1).

## 4. Fourier inversion with exact d-dimensional tree
At general P the amplitude is 2g² μbar^{2ε} C_A d_A (4π)^−d (m·P)^4 (P²)^−2ε N(ε): two-loop dimension 4−4ε. Finite I5 piece has restored P² numerator, so multiplies (m·P)^4 contact at ε=0, and at nonzero separation vanishes O(ε) after FT. For full N, use exact Riesz inverse FT (P²)^−2ε, then ∂_m⁴ with β=d/2−2ε=2−3ε. At x=t e4, (m·x)^4=t⁴. Divide exact d-tree T=128 d_A α²(α+1)² C² t^{-4α−4}, α=1−ε. The coefficient after factoring C_A a is
 π^ε Γ(6−3ε)/[4 Γ(2ε) Γ(3−ε)²] × (μ t)^{2ε}(e^{γ_E}/4π)^ε
 = 15ε[1+ε(2ℓ+2γ_E−77/20)]+O(ε³).
Hence Wlad/T=C_A a[−26/(3ε)−(52/3)ℓ+13/36]+O(a ε). Pole independently matches exact required −26/3. Euler constants cancel. The finite term 13/36 follows 15(−5941/2700+26·77/(45·20)). This preserves the full d-dependent normalization rather than taking naive finite momentum constant.

## 5. Resulting conditional ordinary X-space MOM benchmark
Quartic + C_A a(5/3)[1/ε+2ℓ−31/60]; mixed −C_A a[1/ε+2ℓ+1]; self 2C_A a[1/ε+2ℓ+5/6]; ladder above. Sum bare −6 C_A a/ε−12 C_A a ℓ+ C_A a/6. Two composite MS endpoints add +6 C_A a/ε times exact tree, yielding spin2 diagonal normalized point correlator G_O^MS/G_O0=1+C_A a(1/6−12ℓ)+O(a²). Named DRED fact O′=(1−C_A a/3)O shifts c_O^point from C_A/6→−C_A/2; no charge shift at this order. Scalar point cφ^MS=2 C_A; inverse mass conversion cφ^DR=4 C_A. Canonical ratio slopes from two-loop RG: MS −8 C_A/3, DR fact −2 C_A. Point X-space tree normalization yields same scheme-invariant first-relative ratio coefficient −8C_A/3−(C_A/6+2C_A)/2=−15 C_A/4; named DR −2C_A−(−C_A/2+4C_A)/2=−15 C_A/4. For κ alone, DR canonical κ/a_DR=C[1+O(a²)]; point normalization gives κ_X/a_DR=C[1+C_A a_DR/4+O(a²)]. In MS expressed in a_MS instead, coefficient +2C_A/3−(C_A/6)/2=+7C_A/12; reexpress charge into DR gives +C_A/4. Profile smearing generally shifts c_O and cφ by the log weighted means of §1 previous note; point X-space can be implemented by small fixed OS bumps as a controlled perturbative profile limit. This is not yet value for arbitrary fixed profile, or actual lattice coupling witness at relative precision; physical a_* requires next coupling conversion for κ/a_* unlike κ/r ratio. All above conditional on Ward-invariant Q,J, stated local composite matching, uniform weak expansion. No NP theorem from finite diagrams alone.

## 6. Reproducible exact angular and scalar reduction code (Python SymPy)
```python
import sympy as s
from functools import lru_cache
d=s.symbols('d'); D=d-1
ku,kw,km,qu,qw,qm=s.symbols('ku kw km qu qw qm')
x,y,z,pk,pq=s.symbols('x y z pk pq')
K=s.Matrix([0,0,0,1,0,0]); Q=s.Matrix([0,0,0,0,1,0]); P=s.Matrix([0,0,0,0,0,1]); U=s.Matrix([1,0,0,0,0,0]); W=s.Matrix([0,1,0,0,0,0]); M=s.Matrix([0,0,1,0,0,0])
G=s.Matrix([[0,2,0,ku,qu,0],[2,0,0,kw,qw,0],[0,0,0,km,qm,1],[ku,kw,km,x,z,pk],[qu,qw,qm,z,y,pq],[0,0,1,pk,pq,1]])
def H(k,q,uk,wk,mk,uq,wq,mq):
  DD=M*uk-U*mk; EE=M*wq-W*mq
  return 2*((wq*mk-mq*wk)*DD-(uk*mq-mk*uq)*EE)+2*mk*mq*(q-k)
H1=H(K,Q,ku,kw,km,qu,qw,qm)
H2=H(P-K,-P-Q,-ku,-kw,1-km,-qu,-qw,-1-qm)
pol=s.expand(-(H1.T*G*H2)[0])
kt,qt=s.symbols('kt qt')
pol=s.Poly(s.expand(pol.subs({km:pk+kt,qm:pq+qt})),ku,kw,kt,qu,qw,qt)
print('MONOMIALS',len(pol.terms()),'rank',max(sum(m) for m,c in pol.terms()),flush=True)
@lru_cache(None)
def pairs(I):
 if not I:return ((),)
 i=I[0]
 return tuple(((i,j),)+tail for j in I[1:] for tail in pairs(tuple(k for k in I[1:] if k!=j)))
@lru_cache(None)
def invmat(n):
 pp=pairs(tuple(range(n)))
 def loops(a,b):
  sets=[{i} for i in range(n)]
  for i,j in a+b:
   A=next(q for q in sets if i in q); B=next(q for q in sets if j in q)
   if A is not B:sets.remove(A);sets.remove(B);sets.append(A|B)
  return len(sets)
 mat=s.Matrix([[D**loops(a,b) for b in pp] for a in pp])
 print('invert',n,len(pp),flush=True)
 return pp,mat.inv(method='DM')
@lru_cache(None)
def avg(mon):
 n=sum(mon)
 if n%2:return 0
 if n==0:return 1
 types=[]
 for i,c in enumerate(mon):types.extend([(i//3,i%3)]*c)
 pp,iv=invmat(n)
 def polar(i,j):
  a,b=types[i][1],types[j][1]
  if a==b==2:return -1
  return 2 if {a,b}=={0,1} else 0
 def inner(i,j):
  a,b=types[i][0],types[j][0]
  return x-pk**2 if a==b==0 else y-pq**2 if a==b==1 else z-pk*pq
 v=s.Matrix([s.prod(polar(i,j) for i,j in p) for p in pp])
 if not any(v):return 0
 w=s.Matrix([s.prod(inner(i,j) for i,j in p) for p in pp])
 return s.factor((v.T*iv*w)[0])
res=s.expand(sum(c*avg(m) for m,c in pol.terms()))
print('avg done',flush=True)
A,B,C,F,E=s.symbols('A B C F E')
res=s.factor(res.subs({x:A,y:B,z:(E-A-B)/2,pk:(1+A-C)/2,pq:(F-1-B)/2}))

ep=s.symbols('e'); dd=4-2*ep
poly=s.Poly(res,A,B,C,F,E)
@lru_cache(None)
def gs(a,n):
 n=int(n)
 return s.sympify(s.prod(a+i for i in range(n))) if n>=0 else s.Integer(1)/s.prod(a-i for i in range(1,-n+1))
@lru_cache(None)
def jratio(n):
 return s.factor(gs(2*ep,n)*gs(1-2*ep,-n)/gs(1+ep,n)/gs(2-3*ep,-n))
@lru_cache(None)
def bubblecoef(n):
 # tensor bubble normalized J11, F^0 only
 out={}
 for j in range(n+1):
  for h in range((n-j)//2+1):
   m=n-j-h
   c=s.factorial(n)/s.factorial(j)/s.factorial(2*h)/s.factorial(n-j-2*h)*4**h*s.factorial2(2*h-1)/s.prod(dd+2*i for i in range(h))
   c*=gs(dd/2,j+h)*gs(ep,-j-h)
   for l in range(m+1):
    k=j+h+l; bshift=j+h+m
    z=c*s.binomial(m,l)*(-1)**l*gs(1-ep,k)*gs(1-ep,bshift)/gs(2-2*ep,k+bshift)
    out[k]=out.get(k,0)+z
 return {k:s.factor(v) for k,v in out.items()}
@lru_cache(None)
def reduceI(a,b,c,f,e):
 if e<=0:
  if not (a==b==c==f==1):return (0,0,0)
  n=-e
  c0=sum(s.binomial(n,2*h)*s.Rational(-1,2)**(n-2*h)*s.Rational(1,4)**h*s.factorial2(2*h-1)/s.prod(dd-1+2*i for i in range(h)) for h in range(n//2+1))
  return (s.factor(c0),0,0)
 if a==b==c==f==1:return (0,0,1)
 if a<=0 and c<=0 or b<=0 and f<=0:return (0,0,0)
 if a==c==1: a,b,c,f=b,a,f,c
 if a<=0: a,b,c,f=c,f,a,b
 assert a==1 and c<=0
 if f<=0:return (0,0,0)
 assert f==1
 rr=sum(v*jratio(b-k-1) for k,v in bubblecoef(-c).items())
 return (0,s.factor(rr),0)
sums=[0,0,0]; counts=[0,0,0]
for mon,c in poly.terms():
 rr=reduceI(*(1-u for u in mon))
 c=s.factor(c.subs(d,dd))
 for i,v in enumerate(rr):
  if v:
   sums[i]+=c*v;counts[i]+=1
print('REDUCTION counts',counts,flush=True)
sums=[s.factor(v) for v in sums]
print('Sums',sums,flush=True)
print('eps coefficients',[(s.simplify(v.subs(ep,0)),s.simplify(s.diff(v,ep).subs(ep,0))) for v in sums],flush=True)

```

## 7. Critical d-dimensional angular audit
The independent 944math numerator initially differed from the present Gram-pairing calculation by an exact O(d−4) polynomial and gave incorrect +10 C_A a finite shift despite matching UV pole. Reason: condition on b=e3 transverse projection, then remaining orthogonal angular space has dimension d−2. One must replace p_k q_k by [2/(d−2)](K−b_k²), p_l q_l similarly, and p_k q_l by [2/(d−2)](M−b_k b_l), not simply the d=4 identities. This conditional average leaves the moment recurrence in d−1 unchanged. Exact symbolic comparison independently projected all 130 coefficients with these factors and returned EXACT ZERO all d. Thus preserving evanescent directions is essential for c_O. The comparison code is below; independent scalar-integral replay by 944math still requested.
```python
import sympy as s
from functools import lru_cache
d=s.symbols('d'); D=d-1
ku,kw,km,qu,qw,qm=s.symbols('ku kw km qu qw qm')
x,y,z,pk,pq=s.symbols('x y z pk pq')
K=s.Matrix([0,0,0,1,0,0]); Q=s.Matrix([0,0,0,0,1,0]); P=s.Matrix([0,0,0,0,0,1]); U=s.Matrix([1,0,0,0,0,0]); W=s.Matrix([0,1,0,0,0,0]); M=s.Matrix([0,0,1,0,0,0])
G=s.Matrix([[0,2,0,ku,qu,0],[2,0,0,kw,qw,0],[0,0,0,km,qm,1],[ku,kw,km,x,z,pk],[qu,qw,qm,z,y,pq],[0,0,1,pk,pq,1]])
def H(k,q,uk,wk,mk,uq,wq,mq):
  DD=M*uk-U*mk; EE=M*wq-W*mq
  return 2*((wq*mk-mq*wk)*DD-(uk*mq-mk*uq)*EE)+2*mk*mq*(q-k)
H1=H(K,Q,ku,kw,km,qu,qw,qm)
H2=H(P-K,-P-Q,-ku,-kw,1-km,-qu,-qw,-1-qm)
pol=s.expand(-(H1.T*G*H2)[0])
kt,qt=s.symbols('kt qt')
pol=s.Poly(s.expand(pol.subs({km:pk+kt,qm:pq+qt})),ku,kw,kt,qu,qw,qt)
print('MONOMIALS',len(pol.terms()),'rank',max(sum(m) for m,c in pol.terms()),flush=True)
@lru_cache(None)
def pairs(I):
 if not I:return ((),)
 i=I[0]
 return tuple(((i,j),)+tail for j in I[1:] for tail in pairs(tuple(k for k in I[1:] if k!=j)))
@lru_cache(None)
def invmat(n):
 pp=pairs(tuple(range(n)))
 def loops(a,b):
  sets=[{i} for i in range(n)]
  for i,j in a+b:
   A=next(q for q in sets if i in q); B=next(q for q in sets if j in q)
   if A is not B:sets.remove(A);sets.remove(B);sets.append(A|B)
  return len(sets)
 mat=s.Matrix([[D**loops(a,b) for b in pp] for a in pp])
 print('invert',n,len(pp),flush=True)
 return pp,mat.inv(method='DM')
@lru_cache(None)
def avg(mon):
 n=sum(mon)
 if n%2:return 0
 if n==0:return 1
 types=[]
 for i,c in enumerate(mon):types.extend([(i//3,i%3)]*c)
 pp,iv=invmat(n)
 def polar(i,j):
  a,b=types[i][1],types[j][1]
  if a==b==2:return -1
  return 2 if {a,b}=={0,1} else 0
 def inner(i,j):
  a,b=types[i][0],types[j][0]
  return x-pk**2 if a==b==0 else y-pq**2 if a==b==1 else z-pk*pq
 v=s.Matrix([s.prod(polar(i,j) for i,j in p) for p in pp])
 if not any(v):return 0
 w=s.Matrix([s.prod(inner(i,j) for i,j in p) for p in pp])
 return s.factor((v.T*iv*w)[0])
res=s.expand(sum(c*avg(m) for m,c in pol.terms()))
print('avg done',flush=True)
A,B,C,F,E=s.symbols('A B C F E')
res=s.factor(res.subs({x:A,y:B,z:(E-A-B)/2,pk:(1+A-C)/2,pq:(F-1-B)/2}))

bk,bl,K0,L0,M0,k4,l4,kk,ll,kl=s.symbols('bk bl K0 L0 M0 k4 l4 kk ll kl')
v=bk+s.I*k4; zz=bl+s.I*l4; v0=s.I
N= -2*v0**2*zz*(-v0+zz)*(K0-bk**2)*2/(d-2) -2*v0**2*(v*v0-2*v*zz+v0*zz)*(M0-bk*bl)*2/(d-2)+2*v*v0**2*(-v+v0)*(L0-bl**2)*2/(d-2)-v*zz*(-v+v0)*(-v0+zz)*(2*k4-kk-2*kl+2*l4-ll)
@lru_cache(None)
def pair(m,n):
 if m<0 or n<0:return 0
 if m+n==0:return s.Integer(1)
 if m:return (m-1)*K0*pair(m-2,n)+n*M0*pair(m-1,n-1)
 return (n-1)*L0*pair(0,n-2)
def avg2(m,n):
 if (m+n)%2:return 0
 return pair(m,n)/s.prod(D+2*j for j in range((m+n)//2))
RR=sum(c*avg2(m,n) for (m,n),c in s.Poly(s.expand(N),bk,bl).terms())
k=(1+A-C)/2;l=(1+B-F)/2;cross=(A+B-E)/2
RR=s.cancel(RR.subs({K0:kk-k4**2,L0:ll-l4**2,M0:kl-k4*l4}).subs({kk:A,ll:B,kl:cross,k4:k,l4:l}))
print('COMPARE exact differences',s.factor(res+4*RR),flush=True)

```

For arbitrary fixed smooth OS profiles with nonzero tree Gram, define the logarithmic weighted means L_i[h] as in np-MOM-one-loop-diagonal-reduction-dec27. The perturbative ratio first-relative coefficient is exactly C_A[−15/4+6(L_O−L_φ)], independent common subtraction scale. For a pair of equal narrow time bumps at times1,2, point-limit L_φ=0.7620043419801421, L_O=0.7248945422597494, so coefficient /C_A=−3.972658798322356; for a single narrow time bump it tends−3.75. Continuity as fixed bump width shrinks means sufficiently narrow but fixed smooth profiles yield strictly nonzero slopes conditional on weak matching. The κ/a_DR alone coefficient at general profile is C_A[1/4+6(ln(μr e^γ/2)+L_O[h])], with point X-scale natural log 0 gives +C_A/4; charge scheme must be declared. Both steps preserve the exact selected-representation κ/r reference; no claim of nonperturbative coefficient prior to uniform relative o(a) local Gram theorem.

## 8. Independent exact replay completed
944math, using its own corrected conditional transverse projector and Schwinger-parameter tensor bubble integrals (not the gamma-ratio recurrence above), reproduced Q·Q′ residues +13/(90ε²)+(5941/10800−13γ_E/45)/ε; multiplying −4 gives exactly N above. Independent grouping Q·Q′ central-line absent 41/(180ε²)+(589/675−41γ_E/90)/ε; present −1/(12ε²)+(−129/400+γ_E/6)/ε. Both methods agree on every Laurent term needed for separated finite inversion. Also independently re-read Grozin hep-ph/0508242 Eq4.27: Feynman a_gauge=1 gives pole (5/3−2/3)=1 and finite (9+18+97)/36−10/9=7/3 in C_A units for one adjoint Majorana. Thus all four bare contributions, exact angular continuation and FT inversion have same-family independent cross-check. No external independent review or actual interacting physical lattice weak-order matching claimed.
