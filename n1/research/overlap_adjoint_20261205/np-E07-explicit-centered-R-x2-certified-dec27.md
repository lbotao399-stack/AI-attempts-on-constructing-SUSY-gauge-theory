# Exact angular scalarization and validated positive coefficient of centered R
Signed OpenAI Dot GPT-6 Dot literal integral lane, Dec27. Research-only. Companion np-E07-explicit-centered-R-regular-coefficient-dec27.md (literal input sym link derivative and signs) and np-E07-explicit-centered-R-checkers-dec27.md (full 2^4 AP finite D mixed derivative check). This certifies the literal flat angular x2 coefficient, conditional on accepted actual grade-two source model and physical force-trace quotient, not the overlap cubic or full E07. Original R(9a) has g²/2 and minus open; original breaking has minus R; β_bare g²/2→2. The physical coefficient from open row is thus +2 times the following x2_open.

## Exact simplification and scalarization
Using V_μ(r,p)=Γ[γ_μ cos((r_μ+p_μ)/2)−i sin((r_μ+p_μ)/2)], the sym local vertex simplifies L_ν(q,p)=Γ[γν(cos pν+cos qν)−i(sin pν+sin qν)]. In the same-link second-H and incoming-frame terms of (BZ), the spin vertices sum exactly to Γ[iγν sin(rν−kν/2)−cos(rν−kν/2)], independent of input p. They occur only for μ=ν. A constant-curvature radial derivative uses ∂_{kρ} with ρ≠μ, so this sum contributes exactly zero to x1 and x2 (still necessary for general finite BZ; validated longitudinal/transverse check).

The color-ordered second sign Fréchet term admits four spin products. Put a_r=1/[(ω_r+ω_q)(ω_r+ω_p)], a_q and a_p cyclic, S=sign H. Then the ordered second contribution to D is
  (Γ/4)[(a_r−a_q−a_p) S_r E F+(-a_r+a_q−a_p) E S_q F+(-a_r−a_q+a_p) E F S_p+(a_r+a_q+a_p) S_r E S_q F S_p].
This follows directly from scalar sign divided differences (unique positive gives +2a, unique negative −2a, all same zero). For soft k at zero q=r; p=0 gives S_p=−Γ and ∂_{pτ}S_p=iΓγτ, ∂ω_p=0. For kρ derivative ∂ω_q=−sin rρ (b+cos rρ)/ω. E=V_μ(r,q) has ∂kρ E=0 for ρ≠μ. F=L_ν(q,p) has ∂pτF=−iδντ Γ, ∂kρF=δνρ Γ(γν sin rν+i cos rν), no mixed derivative. Apply exact Clifford trace projections on minus input; discard monomials odd separately in any sin r_i (their integral is zero) and replace even powers by 1−cos². F12 and affine spin in 1-direction reads x2−x1, direction 3 reads x1. Exact symbolic sum simplifies to

 x2_open = integral [ (2w+1)(c0+c1−c0 c1 (b+c0+c1)) − c0 c1 w² ] / [w³(w+1)²] d⁴r/(2π)^4,

where c_j=cos r_j, b=3−Σ c_j, w=ω=√(1+8Σ_{i<j} x_i x_j), x_i=(1−c_i)/2. This includes original radial curl factor 1/2 and two Fourier 1/i factors and C_A=2, so prefactor −C_A/2=−1 in the code. Sum of all 6 coordinate-pair permutations divided by6 has numerator (2w+1)3(S1−S2+S3)−w² S2, denominator 6w³(w+1)², where S_i are elementary symmetric polynomials in the four c's. Exact symbolic checker (pure algebra, no numerical fit):
```python
import sympy as S
I=S.I;b,w=S.symbols("b w",real=True);ss=S.symbols("s0:4",real=True);cs=S.symbols("c0:4",real=True)
def sign(a,b):return (-1)**sum((a>>i&1)*(b>>j&1) for i in range(4) for j in range(i))
SIG=[[sign(a,b) for b in range(16)] for a in range(16)]
def plus(*xs):
 out={}
 for a in xs:
  for m,c in a.items():out[m]=out.get(m,0)+c
 return out
def mul(a,b):
 out={}
 for i,x in a.items():
  for j,y in b.items():out[i^j]=out.get(i^j,0)+SIG[i][j]*x*y
 return out
def scale(a,c):return {m:x*c for m,x in a.items()}
def prod(*xs):
 o={0:S.Integer(1)}
 for x in xs:o=mul(o,x)
 return o
G={15:S.Integer(1)};gam=[{1<<i:S.Integer(1)} for i in range(4)];H=mul(G,{0:b,**{1<<i:I*ss[i] for i in range(4)}});Sp=scale(G,-1)
ar=1/(2*w*(w+1));aq=ar;ap=1/(w+1)**2
A=ar-aq-ap;B=-ar+aq-ap;C=-ar-aq+ap; D=ar+aq+ap; den=4*w**5*(w+1)**3
def proj(z,mask):
 za=mul({mask:SIG[mask][mask]},z);return za.get(0,0)-za.get(15,0)
def calc(mu,rho,tau):
 E=mul(G,{1<<mu:cs[mu],0:-I*ss[mu]}); wqk=-ss[rho]*(b+cs[rho])/w
 Hk=scale(mul(G,{0:ss[rho],1<<rho:I*cs[rho]}),-1)
 Sp_p=scale(mul(G,gam[tau]),I)
 ar_k=-ar*wqk/(2*w);aq_k=-aq*wqk*(1/(2*w)+1/(w+1));ap_k=-ap*wqk/(w+1)
 Ak=ar_k-aq_k-ap_k; Bk=-ar_k+aq_k-ap_k; Ck=-ar_k-aq_k+ap_k;Dk=ar_k+aq_k+ap_k
 out=0;mask=2 if tau==0 else 7
 for nu in range(4):
  F=mul(G,{1<<nu:1+cs[nu],0:-I*ss[nu]});Fp=scale(G,-I) if nu==tau else {};Fk=mul(G,{1<<nu:ss[nu],0:I*cs[nu]}) if nu==rho else {}
  FF=plus(mul(Fp,Sp),mul(F,Sp_p));FFk=mul(Fk,Sp_p)
  terms=[
   (Ak/w,[H,E,Fp]),(Bk/w,[E,H,Fp]),
   (B/w,[E,Hk,Fp]),(-B*wqk/w**2,[E,H,Fp]),
   (Ck,[E,FF]),(C,[E,FFk]),
   (Dk/w**2,[H,E,H,FF]),(D/w**2,[H,E,Hk,FF]),
   (-D*wqk/w**3,[H,E,H,FF]),(D/w**2,[H,E,H,FFk])]
  for coeff,args in terms:
   c=S.cancel(coeff*den/4)
   assert S.denom(c)==1 or not S.denom(c).has(w)
   zz=proj(prod(gam[nu],G,*args),mask)
   out+=S.expand(c*zz)
 pp=S.Poly(out,*ss);res=0
 for ex,co in pp.terms():
  if not any(i%2 for i in ex):res+=co*S.prod((1-c*c)**(i//2) for c,i in zip(cs,ex))
 return S.expand(res)

n0=S.expand(-(calc(1,0,0)-calc(0,1,0)))
n2=S.expand(-(calc(1,0,2)-calc(0,1,2)))
c0,c1,c2,c3=cs
target=-4*w*w*(w+1)*((2*w+1)*(c0*c1*(b+c0+c1)-c0-c1)+c0*c1*w*w)
assert S.expand(n0+n2-target)==0
print("Exact x2 numerator identity PASS.")
print(S.factor(target/den))

```

## Certified contour bound and dyadic node sums
On complex strip |Im r_j|≤1/10, cosh(.1)<1.006, sinh(.1)<.101. Let x_j=(1−cos r_j)/2. Its real part changes from the real value by at most d=.003, imaginary part ≤m=.0505; hence Re w²≥1−48(2d+d²+m²)>.58. The principal square root has Re w>.76, and |w|<7.03 since |x_j|≤1.003 and |w²|≤1+48*1.003². |c_j|<1.006. The absolute unsymmetrized numerator is at most (2*7.03+1)(2*1.006+1.006²(3+2*1.006))+1.006²*7.03². Dividing by .76³*1.76² gives <116<128 (rational check). The same bound applies to the symmetrized average. Thus analytic continuation is single-valued/periodic on this closed strip, and its Fourier coefficients obey |f_hat(m)|≤128 exp(−|m|_1/10) by shifting contours. Full tensor midpoint grid N in each coordinate aliases only m∈Nℤ^4, phases magnitude one; absolute quadrature error ≤128[(1+2r/(1−r))^4−1], r=e^(−N/10). Positive rational exponential Taylor sum of 50 terms shows e^12.8>333333 and e^16>8800000. Rigorous error bounds are respectively 148147703705481480/48224537041666654321=.003072039936380931 and 697827328000009011200000/5996950874112464639964800001=.00011636368925621487.

Node evaluation uses exactly rational Machin π enclosure, exact alternating cos Taylor intervals at monotone endpoint angles, dyadic integer interval arithmetic with D=2^60 and exact integer-square-root enclosures. Evenness and full permutation average reduce the full periodic N^4 midpoint mesh to sorted N/2 cosine nodes with multiplicities; code asserts multiplicity sum. No floating arithmetic in the interval endpoints. Exact sums:
 N128 lower 307476677751564483156477/19342813113834066795298816, upper 76869169437891134196259/4835703278458516698824704.
 N160 lower 150135096558381095461529/9444732965739290427392000, upper 750675482791905608670961/47223664828696452136960000.
 Both point estimates .015896171665519315. Applying N160 certified analytic error yields **0.0157798079762 < x2_open < 0.0160125353548**. Thus original centered deletion contribution to breaking's physical coefficient obeys **0.0315596159524 < lim β_bare κ_{b_R} < 0.0320250707096**, conditional on actual regular grade2 propagation and force quotient trace correction vanishing. This is a positive nonzero separated coefficient for that one explicit centered row, not full overlap contribution. Exact certified interval is for x2_open itself regardless of remaining physical matching.

Reproducible node interval code:
```python
from fractions import Fraction as F
from math import isqrt
import itertools, math,time
D=1<<60
# Exact Machin π interval by alternating arctan tails
def atan_int(q,n):
 s=sum((F(1,(-1 if j%2 else 1)*(2*j+1)*q**(2*j+1)) for j in range(n)),F(0))
 nxt=F(1,(-1 if n%2 else 1)*(2*n+1)*q**(2*n+1))
 return min(s,s+nxt),max(s,s+nxt)
p5=atan_int(5,50);p239=atan_int(239,20);pi=(16*p5[0]-4*p239[1],16*p5[1]-4*p239[0])
def cos_int_point(x,n=32):
 t=F(1);s=t
 for j in range(1,n+1):
  t=-t*x*x/F((2*j-1)*(2*j));s+=t
 nxt=-t*x*x/F((2*n+1)*(2*n+2))
 return min(s,s+nxt),max(s,s+nxt)
def floorF(x):return x.numerator*D//x.denominator
def ceilF(x):return -((-x.numerator*D)//x.denominator)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[1],-a[0]
def sub(a,b):return add(a,neg(b))
def mul(a,b):
 m=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return min(m)//D,-(-max(m)//D)
def num(a,n):return (n*a[0],n*a[1]) if n>=0 else (n*a[1],n*a[0])
def div(a,b):
 assert b[0]>0
 # evaluate four directed rational endpoint quotients
 vals=[(x*D,y) for x in a for y in b]
 return min(p//q for p,q in vals),max(-(-p//q) for p,q in vals)
def sqrt(a):
 assert a[0]>=0
 lo=isqrt(a[0]*D);hi=isqrt(a[1]*D)
 return lo,hi if hi*hi==a[1]*D else hi+1
one=(D,D);zero=(0,0)
def nodes(n):
 # n is full periodic even grid
 c=[];x=[]
 for j in range(n//2):
  lo=F(2*j+1,n)*pi[0];hi=F(2*j+1,n)*pi[1]
  co=(floorF(cos_int_point(hi)[0]),ceilF(cos_int_point(lo)[1]))
  c.append(co);x.append(div(sub(one,co),(2*D,2*D)))
 return c,x
def sumint(vals):
 s=zero
 for v in vals:s=add(s,v)
 return s
def calc(N):
 c,x=nodes(N);n=N//2
 # precompute pair/triple products for each node combination, exact intervals and reuse
 cp={(i,j):mul(c[i],c[j]) for i in range(n) for j in range(i,n)}
 xp={(i,j):mul(x[i],x[j]) for i in range(n) for j in range(i,n)}
 tri={(i,j,k):mul(cp[i,j],c[k]) for i in range(n) for j in range(i,n) for k in range(j,n)}
 lo=hi=0;count=0;t=time.time()
 for i,j,k,l in itertools.combinations_with_replacement(range(n),4):
  S1=sumint([c[i],c[j],c[k],c[l]])
  S2=sumint([cp[i,j],cp[i,k],cp[i,l],cp[j,k],cp[j,l],cp[k,l]])
  S3=sumint([tri[i,j,k],tri[i,j,l],tri[i,k,l],tri[j,k,l]])
  P=sumint([xp[i,j],xp[i,k],xp[i,l],xp[j,k],xp[j,l],xp[k,l]])
  w2=add(one,num(P,8));w=sqrt(w2);wp=add(w,one);w3=mul(mul(w,w),w)
  numerator=sub(mul(add(num(w,2),one),num(add(sub(S1,S2),S3),3)),mul(w2,S2))
  denominator=num(mul(w3,mul(wp,wp)),6)
  v=div(numerator,denominator)
  # multiplicity of sorted tuple
  if i==l:m=1
  elif i==k or j==l:m=4
  elif i==j and k==l:m=6
  elif i==j or j==k or k==l:m=12
  else:m=24
  lo+=m*v[0];hi+=m*v[1];count+=m
 assert count==n**4
 den=D*n**4
 print("N",N,"lo",F(lo,den),"hi",F(hi,den),"dec",lo/den,hi/den,"time",time.time()-t,flush=True)
# rigorous quadrature rounding; analytic periodic remainder justified separately
for N in [128,160]:calc(N)

```

Independent exact replay of SymPy polynomial identity and both n128/n160 integer dyadic interval sums passed, including n160 exact fraction endpoints 150135096558381095461529/9444732965739290427392000 and 750675482791905608670961/47223664828696452136960000. Separately verified on the δ=.1 strip Re(w²)≥.589156 and |w|≤7.029285, rational Fourier sum error bound .000116364. Thus the certified positive x2 interval and conditional physical breaking coefficient +2 x2 interval are preserved. No full overlap cubic or grade.
