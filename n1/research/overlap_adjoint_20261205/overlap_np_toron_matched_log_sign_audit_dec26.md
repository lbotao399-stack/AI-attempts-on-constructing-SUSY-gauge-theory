# Exact sign obstruction and regularized quadrature target for N=4, separation two

26 December UTC. Independent sign-check follow-up to overlap_np_fixed_volume_KS_matched_audit_dec26.md and scope lane numeric note overlap_np_toron_matched_log_integral_numeric_dec26.md. No repo, score or physical continuum claim.

## 1. Exact sign-changing regular integrand

The total matched coefficient for N=4,r_sep=2 is numerically approximately −0.0085737 from the scope lane (not an interval). A universal pointwise inequality K_MB−K_*≤0 is false. I checked exact algebraic rational intervals for two regular flat holonomies, using only integers, fractions and interval square roots with isqrt at a rational mesh 10^-18, no floating-point comparison. Native Kstar/free P0 values are enclosed by:

 C0=−9/160 (exact rational), −0.038004229300091 < P0,03 < −0.038004229300090.
 K_MB−K_* > 0.00215420153278547 at θ=(π/2,π/2,π/2,0).
 K_MB−K_* <−0.00736331942689260 at θ=(0,0,0,π/2).

Neither flat tuple is a fermion zero (at least one θ=0). Thus weighted regular sign genuinely requires an integral or an additional symmetry inequality. The finite calculation used exact sin/cos values at multiples of π/4, SQ=√2/2 enclosed by rational isqrt, λ=4Σa_i with a_i=(1−cos q_i)/2, c_i=1−a_i, clover symbol from previous audit, and Γ denominator R+B>0 at both configurations. For separation 2 all shifted phase values at these specific points are 0,±1,±i, so no trigonometric rounding enters. Every arithmetic operation uses outward interval endpoints via Fraction, square root a and b bounds floor(monotone isqrt(a*10^36))/10^18 and its upper successor. The assertions used interval endpoint >0 or <0 directly. Approximate displayed bounds have been rounded outward.

Reproducible short exact checker (all comparisons to rational numbers):
```python
from fractions import Fraction as F
from math import isqrt
from itertools import product
P=10**18
class I:
 def __init__(s,a,b=None):s.a=F(a);s.b=F(a if b is None else b)
 def __add__(s,t):
  t=asI(t);return I(s.a+t.a,s.b+t.b)
 __radd__=__add__
 def __neg__(s):return I(-s.b,-s.a)
 def __sub__(s,t):return s+-asI(t)
 def __rsub__(s,t):return asI(t)+-s
 def __mul__(s,t):
  t=asI(t);v=[s.a*t.a,s.a*t.b,s.b*t.a,s.b*t.b];return I(min(v),max(v))
 __rmul__=__mul__
 def __truediv__(s,t):
  t=asI(t);assert t.a>0 or t.b<0;return s*I(1/t.b,1/t.a)
 def __rtruediv__(s,t):return asI(t)/s
 def sq(s):return I(0 if s.a<=0<=s.b else min(s.a*s.a,s.b*s.b),max(s.a*s.a,s.b*s.b))
 def sqrt(s):
  assert s.a>=0
  a=isqrt((s.a.numerator*P**2)//s.a.denominator)
  b=isqrt((s.b.numerator*P**2)//s.b.denominator)+1
  return I(F(a,P),F(b,P))
def asI(t):return t if isinstance(t,I) else I(t)
SQ=I(2).sqrt()/2
sin=[I(0),SQ,I(1),SQ,I(0),-SQ,I(-1),-SQ];cos=sin[2:]+sin[:2]
ph=[(I(1),I(0)),(I(0),I(-1)),(I(-1),I(0)),(I(0),I(1))]
pts=list(product(range(4),repeat=4));V=256
def calc(h):
 Cr=I(0);Ci=I(0);Tr=I(0);Ti=I(0)
 for idx in pts:
  q=[(2*x+y)%8 for x,y in zip(idx,h)]
  c=[(1+cos[t])/2 for t in q];s=[(1-cos[t])/2 for t in q]
  la=4*sum(s)
  num=4*((c[0]+c[1])*(c[2]*s[2]+c[3]*s[3])+(c[2]+c[3])*(c[0]*s[0]+c[1]*s[1]))
  coef=I(0) if la.a==la.b==0 else num/la
  a,b=ph[q[3]%4];Cr+=a*coef/V;Ci+=b*coef/V
  p=[(x+1)%8 for x in q];f=[sin[t] for t in p]
  B=3-sum(cos[t]for t in p);R=(B.sq()+sum(t.sq() for t in f)).sqrt();den=R+B
  assert den.a>0
  a,b=ph[p[3]%4];Tr+=b*f[3]/den/V;Ti-=a*f[3]/den/V
 return Cr,Ci,Tr,Ti
C0,C0i,P0,P0i=calc((0,0,0,0))
Kstar=6*(C0*P0-C0i*P0i)+8*P0/V
assert C0.a==C0.b==F(-9,160)
assert F('-0.038004229300091')<P0.a<P0.b<F('-0.038004229300090')
for h in [(1,1,1,0),(0,0,0,1)]:
 C,Ci,T,Ti=calc(h)
 diff=2*(C0*P0-C0i*P0i)+4*(C*T+Ci*Ti)-Kstar
 if h==(1,1,1,0):assert diff.a>F('0.00215420153278547')
 else:assert diff.b<F('-0.00736331942689260')
```

For general real θ and separation two on N4, the Fourier phases simplify exactly: q4=k4+θ4/2, so e^-2iq4=(-1)^{kindex4}e^-iθ4; for AP qf4=p4+θ4/2, e^-2iqf4=−i(-1)^{kindex4}e^-iθ4. The charged gauge C and temporal spin T carry the same e^-iθ4 factor, leaving a real product of alternating finite sums. This removes explicit complex conjugation in a certified quadrature.

## 2. Symmetrized regular integral and removable corner factors

The weight for isotropic N4 is invariant under every axis permutation and independent sign flip, so one may integrate the average of K_MB over all permutations. The unpermuted K real response is also even in each θ coordinate: the clover scalar R(q) is separately even in each q; temporal reflection sends C to its conjugate and T to its conjugate, preserving Re(conj C T); spatial flips permute momentum sums unchanged. This argument is exact for the AP grid. A numerical 4000-point test of the permutation-averaged difference found no positive points (range approximately −.00642 to −9e−5), in contrast to the exact unpermuted counterexample. This is only a promising target for interval certification, not proof of negativity even after symmetrization.

A certified quadrature should not evaluate w and K−K* independently near singular corners. There is an exact smooth regularization using Duffy coordinates θ=rα with α_i=1 on one positive max sector and r∈[0,π/2]. Let λ0=4Σ sin²(r α_i/N). Factor λ0=r² d0(r,α), where d0 is the entire sinc squared expression. Its real lower bound is 16/(π² N²), using α_i=1 and |r α_i/N|≤π/(2N). Define

 G(θ)=(16/N⁴) d0^-2 ∏_{k≠0}[λ(k)/λ(k+2θ/N)]²,
 P(θ)=∏_{p AP} t_p(θ)^2/t_p(0)^2,
 t_p=(ω_p+B_p)/(2ω_p).

Then r⁴w=G P. All nonzero periodic λ are bounded below away from zero on the center-folded box (for N4 ≥2−√2), and ω_p²=1+2Σ_{i<j}(1−cos p_i)(1−cos p_j)≥1 on all real p, including the fermion zero corner. Thus these factors extend to a fixed complex neighborhood of the Duffy real box, using the analytic positive square-root branch for ω.

At the fermion zero do not evaluate T separately. Use the exact product identity
 P T(θ) = [∏ t_p(0)^−2]/V Σ_p [e^-iqf4 rsep (−i sin qf4) t_p(θ)/(2ω_p)]∏_{p'≠p} t_{p'}(θ)^2.
This follows from t_p²/(ω+B)=t_p/(2ω), is an analytic weighted source through the zero, and can be bounded directly without division by a small R+B. For the gauge k=0 clover term, R(q) numerator and λ0 both vanish quadratically; using sin(r α/N)/r factors gives an analytic quotient with the same nonzero d0. For explicit cancellation at r=0, write a_i=sin²(q_i/2), A=a1+a2, B=a3+a4, A2=a1²+a2², B2=a3²+a4². Its exact scalar is

 R(q)=2+[−2(A2+B2)−2AB+A B2+B A2]/(A+B).

The bracket is O(r²) on the Duffy chart. Thus C(θ) has a genuine analytic continuation at r=0 in each max chart, with C(0)=C0+2/V. Use same even symmetries. For complex extension of Re(conj C T), replace it by half the sum of the two analytic phase-reversed products; at real θ these are conjugates by exact momentum symmetry. Equivalently at N4 separation two cancel the common phase and directly use the alternating real sums.

The final Duffy numerator integrand r³w(K−K*) is exactly

 (1/r) G(θ) [2(C0P0−K*/2) P(θ)+4 P(θ) Re(conj C T)].

Bracket vanishes at r=0 exactly from C(0)=C0+2/V, T(0)=P0, P(0)=1; it is even in r, so the displayed 1/r is removable giving an analytic O(r) function. Thus no improper-singular numerical interval grid is required: an actual certificate may use Taylor models or interval Gauss quadrature on the compact Duffy cube, evaluate the derivative quotient of the even bracket near r=0, and use polynomial weighted source through AP zero. A uniform complex strip can be established by the positive real lower bounds above and Cauchy continuity; a computable higher-order quadrature error then follows. However the determinant products make a naive natural interval evaluation or a crude global complex sup bound too loose unless cancellation and pair grouping are retained. I did not execute a full interval quadrature with sufficiently small certified remainder for the four-dimensional integral. Therefore the actual total sign is still numerical evidence only, not a mathematically proved inequality. No rounding or uncertified extrapolation is promoted to sign certificate.
