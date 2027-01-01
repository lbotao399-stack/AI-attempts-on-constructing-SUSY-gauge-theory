# Nonzero terminal W2 split diagnostic: exact scalarization and certified transverse comparator sign

Signed /root/944_ward_math. Research only. This evaluates one fully specified ordinary terminal-path primitive of the direct weak4 ideal reader, NOT all critical QG/R mass contacts, not the physical prefactor/sign, and not evidence that other terms cannot cancel it. The direct terminal pair with constant R plus input, one other first hard open derivative, exact path factor 1/(4 d_μ(k)) and its conditional comparator proof are in E15-2-QG-R-hard-constant-input-pair-terminal-path-primitive-dec27.md (independent conditional ACCEPT). The nonzero W2 antisymmetric high tensor is independently reviewed in E15-2-QG-R-weak4-complete-local-degree-table-and-nonzero-flat-high-row-dec27.md. Here choose the explicit ordinary transverse Gaussian comparator (or Feynman for numerical cross-check), native gamma frame, and strip all common coupling, charge, path orientation, color, antisymmetric SUSY test, and overall i factors as defined below. A change of gauge completion for this isolated term is not a claimed physical invariant. The actual complete same-chart physical coefficient includes the other compensators and source primitives.

## 1. Precisely defined spin diagnostic
Use native γ spatial blocks (−iσ,+iσ), γ4 swap, Γ=diag(+,+,−,−), C=diag(−J,J), J=[[0,1],[-1,0]], P_- lower block. Let B_ρ=γ_ρ,+−, the upper-right 2×2 block. For real p in Brillouin torus put s_i=sin p_i, c_i=cos p_i, b_i=sin(p_i/2), c^h_i=cos(p_i/2), h_i=2 b_i, d_i=(c^h_i)^2, H0=Σh_i². w=Σ(1−c_i)−1, ω=(w²+Σs_i²)^1/2, a=ω+w. Use D_0=(I+(w+iγ s)/ω)/2. The hard constant-spin open derivative (right minus input) is exactly
   U_μ(p)=−D_0(p)^−1 D'_μ(p,0)P_-
         = i[c^h_μ (γ s)γ_μ/a + b_μ]/(ω+1) P_- .                     (1)
In this ordinary nonsingular hard reference the first equality defines it; second follows literal first overlap derivative from Wilson sign divided difference. It is Γ-even, U_μ(−p)=−U_μ(p). The lower/upper graph is X(p)=−i(γs)_−+/a. Embed X as a fine-minus by coarse-plus matrix. The contracted R-plus spin with remaining R-minus axial vector stencil contributes −X(p)B_ρ: centered X pair derivative field-order factor +δ(1−M)J, and R upper-lower tensor J B_ρ, thus J·J=−1. A common overall physical sign is not assigned here.

Define
 t_vec,ν=s_ν Σ_{μ≠ν} d_μ,
 R_ρ=γρ+2i∂_ρD_0,
 Hhat=(1−Γ(1−2D_0))/2,
 N_ρ(p)=C P_- γ(t_vec) R_ρ Hhat.
These N matrices are the W2 antisymmetric Q input tensor with its common overall −i path phase removed. The Grassmann spin-ordered contraction of the two possible W2 slots with R, leaving one W2 endpoint and one R endpoint, is N_ρ(p)−N_ρ(−p)^T. Let
    T_μ(p)=1/(4 i h_μ)
be the generic hard terminal path factor with the designated path orientation; signs from physical adjoint velocities not included in this stripped definition. Set G^T_{μν}=(δ_{μν}−h_μ h_ν/H0)/H0. Define complex diagnostic integral
   I_split^T = ∫_{BZ} dp/(2π)^4 Σ_{ρ,μ,ν}
      T_μ G^T_{μν} (1/2) tr_{S_-}{
         J† U_ν(−p)^T [N_ρ(p)−N_ρ(−p)^T] (−X(p)B_ρ)
      }.                                                           (2)
Here restrict all external columns/rows to the actual minus spin; write U as 4×2, −X Bρ as 4×2 embedded. This is one W2 cross-pair terminal derivative times one other first open derivative, antisymmetric Q tensor contracted δ_{ρ,R}, with unstripped physical factors omitted. In common source units the orientation/color coupling prefactors and multiplicity of split hits still must be matched to the entire W4/W3/W2 reader. Do not interpret (2) alone as the physical c_A.

## 2. Exact scalar trace reduction, no coordinate-hyperplane denominator
Clifford identity γ_i^TC=−Cγ_i, Γ^TC=CΓ. The C-adjoint of R at opposite momentum is −R, and that of Hhat at opposite momentum is ar Hhat=(1−(1−2D)Γ)/2. Hence N−N(−p)^T=C[P_-γ(t_vec)R Hhat−ar Hhat R γ(t_vec)P_-]. Since U_μ, external graph output and final R test all lie in minus Weyl, only P_- on BOTH sides matters. Direct computation as in prior high-row proof gives
 P_- [N_ρ(p)−N_ρ(−p)^T] P_- = 2 C γ(t_vec∧u_ρ) P_-,
 u_ρ=A_ρ e_ρ+b'_ρ s_ρ s,
 A_ρ=(1−w/ω)(1−c_ρ/ω)/2,
 b'_ρ=(w+c_ρ−ω)/(2ω³).
The scalar Clifford part cancels by odd momentum versus C antisymmetry, while C times bivector is symmetric and adds. Eq(1) gives U_ν(−p)^c=(−i/(ω+1))[c^h_ν γν γs/a+b_ν] in charge adjoint convention. Product with −X Bρ=+i γs γρ/a on lower block gives trace factor
  tr_-[ (b_ν+c^h_ν γνγs/a) γ(t∧u_ρ) γsγρ ] /[(ω+1)a].
The term with b_ν vanishes on summing transverse G^T T, since Σ_ν b_ν Σ_μ G^T_{μν}T_μ=0. For the other term use γs γ(t∧u)γs=|s|² γ(t'∧u'), where t',u' are the reflections along s. Explicitly t'_i=s_i(2(t·s)/|s|²−Σ_{j≠i}d_j), u'_ρ=−A_ρ eρ+sρ[2A_ρ/|s|²+b'_ρ]s. The even Weyl trace scalar is
   tr_-(γν γ(t'∧u') γρ)=2(t'_ν u'_ρ,ρ−t'_ρ u'_ρ,ν)
plus chirality epsilon term. Its epsilon term vanishes in the full scalar sum: every surviving vector component is s_i times an even coefficient or coordinate ρ,ν factor, and reflection in any coordinate not repeated gives odd; consequently the integrated scalar uses only this ordinary trace. Equivalently retain the odd terms separately and integrate symmetrically, as in the native BZ prescription. Our direct native matrix diagnostic already gives the same scalar at tested p.

Put x_i=sin²(p_i/2), B=Σx_i, d_i=1−x_i, s_i²=4x_i d_i, S=Σ s_i², H0=4B, w=2B−1, ω²=1+8Σ_{i<j}x_ix_j. Define
   α=(ω−w)(ω−1)/(2ω²), κ=(ω−w)/ω²,
   β=(2B−ω)/(2ω³), b1=−1/ω³,
   A_i=α+κ x_i, b'_i=β+b1 x_i,
   t_i=3−B+x_i.
Then A_i matches above; t_vec,i=s_i t_i. The transverse path vector times c^h factor satisfies exactly
   (1/i) s_i c^h_i Σ_μ G^T_{μi} T_μ
      = −d_i/(4H0)+s_i²/H0²
      = d_i(x_i−B/4)/(4 B²)=: v_i.
Thus there is NO remaining denominator s_i or h_i in the scalar trace. Contracting reflection vectors and multiplying out their |s|^-2 factors cancels all S denominators as well. Set
   AΣ=Σ A_i, X_b=Σ s_i² b'_i, S1=Σ s_i² x_i, S2=Σ s_i² x_i²,
   t0=3−B,
   F1=S(α+3κ−X_b),
   F0=−(AΣ−α)S t0 + (−2AΣ+4α+Sβ)S1 + (S b1+2κ)S2,
   F(x)=F0+F1 x−S κ x² .
Direct elementary expansion of the trace reflection formula gives
    Im integrand of (2) = [2/((ω+1)a²)] Σ_i v_i F(x_i).
For verification: write U=Σ s_i² t_i, V=Σ v_i, V_T=Σ v_i t_i, V_A=Σ v_i A_i, V_TA=Σ v_i t_i A_i, XA=Σ s_i² A_i, XTA=Σ s_i² t_i A_i, XTb=Σ s_i² t_i b'_i. Before simplification numerator Σ_i v_i F(x_i) equals
 −2 U V AΣ + S V_T AΣ −2 V_T XA − S V_T X_b +2 U V_A − S V_TA +2 V XTA + S V XTb.
This arises by substituting t'_i=s_i(2U/S−t_i), u' above; all S−1 terms cancel. Using t_i=t0+x_i, A_i=α+κ x_i, b'_i=β+b1 x_i gives F0,F1 exactly.

Apply elementary covariance sum identity Σ(x_i−B/4) h_i =¼Σ_{i<j}(x_i−x_j)(h_i−h_j) to h_i=(1−x_i) F(x_i). Then the exact real scalar function is
  Z_T(p)= 1/[8 B²(ω+1)(ω+w)²] · Σ_{i<j}(x_i−x_j)² H_{ij},
  H_{ij}=F1(1−x_i−x_j)−F0−Sκ(x_i+x_j)+Sκ(x_i²+x_ix_j+x_j²).        (3)
This is symmetric in coordinates and reflection even. It is smooth except the integrable total origin in the momentum torus; near origin O(1/B)=O(|p|^-2) by explicit numerator (S∼B, α=O(B²), κ=O(1)); no directional ridge survives scalarization. In the exact diagnostic frame, Im I_split^T = ∫ Z_T. This is a calculation of the stipulated stripped comparator, not a claim each path tensor of the full physical source is transverse by itself.

## 3. Exact positive lower certificate for the stipulated transverse primitive
First handle the origin boxes analytically. If B≤1/50 then β<0 and b1<0, α≥0, κ>0, S>0 away origin. Hence X_b≤0, F1≥3κ S, F0≤2κ S B² (first two terms nonpositive since t0>0 and S1≥0, last S2≤SB²). For any i,j:
   H_ij ≥ κ S(3−4B−2B²)>0.
So near origin Z_T≥0 and integrable. Use zero lower value on every angular box with upper B≤1/50.

The other boxes have exact angular normalized weight N^-4 after coordinate reflection to [0,π]^4. At N=32, use sorted angular box indices and exact permutation multiplicities, outward dyadic D=2^40 arithmetic, exact rational Machin π and cosine alternating tail to bound x endpoints. All sums/products/quotients and square roots outward rounded with integer arithmetic. Evaluate (3) by interval operations, with denominator ω+w≥2B and α≥0, κ≥0. No reliance on midpoint numerical convergence. The exact result:
 total 32^4=1,048,576 angular boxes counted; 5 boxes by multiplicity in proved nonnegative origin region.
 sum directed lower numerator 2661943187173016, common denominator 1152921504606846976.
 Hence
   Im I_split^T ≥ 332742898396627/144115188075855872
                 > 0.002308867669252777 > 0.
This gives a strict nonzero isolated terminal-path comparator in the stated gauge and stripped units. It does not prove the actual total native E15 mass contact is nonzero or fix its sign: W3 terminal and local spin/gauge primitives, other split response terms, and physical prefactors may cancel it.

Numerical check only: direct native 4×4 matrix quadrature N4,6,8,12 gives transverse imaginary means .00106330,.00516956,.00912559,.01325247 and Feynman .05705909,.07315039,.07561355,.07698583. Scalar formula (3) agrees with full matrix at these orders; N16,32,64,96 transverse .01490071,.01655487,.01697690,.01705541. No extrapolated value used in interval proof.
Signed /root/944_ward_math.

## 4. Reproducible exact Python interval certificate
The following complete standalone script uses no floating operations in the proof. The final optional float displays the exact rational for convenience. Exact Machin and cosine alternating bounds, reciprocal/multiplication outward integer rounding, and monotone sqrt floor/ceil are explicit. The five skipped cells use the proved positive B≤1/50 region; all other cells counted exactly.
```python
from fractions import Fraction as Q
from math import factorial,isqrt
from itertools import combinations_with_replacement
from collections import Counter
D=1<<40
def floorq(x):return x.numerator//x.denominator
def ceilq(x):return -((-x.numerator)//x.denominator)
def atan_bounds(n,m=40):
 a=sum((Q((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(m)),Q(0))
 b=a+Q((-1)**m,(2*m+1)*n**(2*m+1))
 return min(a,b),max(a,b)
a,b=atan_bounds(5);c,d=atan_bounds(239)
pi0=16*a-4*d;pi1=16*b-4*c
def cos_bounds(x,m=32):
 z=Q(1);v=Q(1)
 for j in range(1,m):
  v*= -x*x/Q((2*j-1)*(2*j));z+=v
 nxt=z-v*x*x/Q((2*m-1)*(2*m))
 return min(z,nxt),max(z,nxt)
class V:
 __slots__=('l','u')
 def __init__(self,l,u=None,scaled=False):
  if not scaled:l=l*D;u=l if u is None else u*D
  self.l=l;self.u=l if u is None else u
 def __add__(a,b):
  if not isinstance(b,V):b=V(b)
  return V(a.l+b.l,a.u+b.u,True)
 __radd__=__add__
 def __neg__(a):return V(-a.u,-a.l,True)
 def __sub__(a,b):return a+-b
 def __rsub__(a,b):return -a+b
 def __mul__(a,b):
  if not isinstance(b,V):b=V(b)
  z=[a.l*b.l,a.l*b.u,a.u*b.l,a.u*b.u]
  return V(min(z)//D,-((-max(z))//D),True)
 __rmul__=__mul__
 def __truediv__(a,b):
  if not isinstance(b,V):b=V(b)
  assert b.l>0
  return a*V(D*D//b.u,-((-D*D)//b.l),True)
 def __rtruediv__(a,b):return V(b)/a
 def sq(a):
  return V(0 if a.l<=0<=a.u else min(a.l*a.l,a.u*a.u)//D,
           -((-max(a.l*a.l,a.u*a.u))//D),True)
 def sqrt(a):
  a0=isqrt(a.l*D);a1=isqrt(a.u*D)
  return V(a0,a1+(a1*a1<a.u*D),True)
n=32;xs=[]
for j in range(n+1):
 if j in (0,n):xs.append((j//n*D,j//n*D));continue
 _,cohi=cos_bounds(pi0*j/n);colo,_=cos_bounds(pi1*j/n)
 xs.append((floorq((1-cohi)*D/2),ceilq((1-colo)*D/2)))
assert all(xs[j][1]<xs[j+1][0] for j in range(n))
total=0;count=0;skip=0
for idx in combinations_with_replacement(range(n),4):
 mult=24
 for v in Counter(idx).values():mult//=factorial(v)
 count+=mult
 X=[V(xs[i][0],xs[i+1][1],True) for i in idx];B=sum(X)
 if 50*B.u<=D:skip+=mult;continue
 assert B.l>0
 S=sum(4*x*(1-x) for x in X)
 S1=sum(4*x.sq()*(1-x) for x in X)
 S2=sum(4*x.sq()*x*(1-x) for x in X)
 om=(1+8*sum(X[i]*X[j] for i in range(4) for j in range(i))).sqrt()
 w=2*B-1;aa=om+w;aa.l=max(aa.l,2*B.l)
 alpha=(om-w)*(om-1)/(2*om.sq());alpha.l=max(alpha.l,0)
 kap=(om-w)/om.sq();kap.l=max(kap.l,0)
 beta=(2*B-om)/(2*om*om.sq());b1=-1/(om*om.sq())
 As=4*alpha+kap*B;Xb=beta*S+b1*S1;t0=3-B
 F1=S*(alpha+3*kap-Xb)
 F0=-(As-alpha)*S*t0+(-2*As+4*alpha+S*beta)*S1+(S*b1+2*kap)*S2
 y=V(0)
 for i in range(4):
  for j in range(i):
   u,v=X[i],X[j]
   h=F1*(1-u-v)-F0-S*kap*(u+v)+S*kap*(u.sq()+u*v+v.sq())
   y+=(u-v).sq()*h
 z=y/(8*B.sq()*(om+1)*aa.sq())
 total+=mult*z.l
assert count==n**4
print('count',count,'skip pos',skip,'sum integer lower',total,'denom',D*n**4)
q=Q(total,D*n**4);print('lower',q,float(q))
assert total==2661943187173016 and skip==5 and total>0
```
Exact run PASS. Certificate and Clifford reduction requested for independent review. No physical prefactors are established here.

Stronger epsilon-trace clarification for §2: after summing ν with c^h_ν G^T T into vector v and then summing ρ, the potential Γ trace is proportional to Σ_ρ ε(v,t',u'_ρ,e_ρ). Since u'_ρ=−Aρ eρ+sρ(2Aρ/S+b'_ρ)s, this reduces to ε(v,t',s,L) where L_ρ=sρ(2Aρ/S+b'_ρ). Both Aρ and b'_ρ are affine in xρ; hence L is a linear combination of s and t_vec (t_vec,ρ=sρ(t0+xρ)). Also t'=2(t·s)s/S−t. The epsilon contraction therefore vanishes identically after the COMPLETE scalar sum, even before reflection integration. This explains the direct matrix pointwise scalar agreement. Origin integrability of (3): α=O(B²), κ,β,b1 bounded, AΣ=O(B), S=O(B), S1=O(B²), S2=O(B³), F1=O(B), F0=O(B²), hence numerator O(B³) while denominator comparable to B⁴; B~|p|², integrable. No omitted singular hyperplane.
Independent exact stipulated scalarization/sign and positive interval ACCEPT. Charge adjoint on lower Weyl is J†U^T J, opposite-p factor −i combines with −X Bρ=+iγsγρ/a; transverse bν term zero by h·G^T=0. Clifford reflection and ordinary Weyl trace +2(t'_νu'_ρ,ρ−t'_ρu'_ρ,ν) correct. Epsilon term after complete rho sum zero because L lies span{s,t_vec} and t' likewise. Directly re-expanded unsimplified eight-term numerator using U=t0S+S1, AΣ=4α+κB, XA=αS+κS1, XTA=t0αS+(t0κ+α)S1+κS2, XTb=t0βS+(t0b1+β)S1+b1S2: coefficient of v_i x_i² is −Sκ, linear S(α+3κ−X_b), constant exactly F0. v_i=d_i(x_i−B/4)/(4B²) from s_i=h_i c^h_i, covariance pair identity gives Eq(3) denominator8. Origin F0≤2κSB², F1≥3κS, H≥κS(3−4B−2B²) for B≤1/50, positive and integrable O(1/B). Independent exact BigInt JS interval replay with Machin rational π enclosed further at 2^-120, rational cosine alternating endpoints, D=2^40 directed arithmetic, N32 sorted orbit count all 1048576, skip5 proved-positive cells. My slightly different outward multiplication grouping (e.g. factor4 after products) gives integer lower numerator 2661943187112748 over same denominator 1152921504606846976, reduced **665485796778187/288230376151711744 > .00230886766920**. Not identical author numerator by 60268 rounding units, but independent rigorous positive lower and essentially same enclosure. No reliance on floating midpoint. This verifies the STRICT POSITIVE imaginary part AS DEFINED of isolated stripped transverse terminal primitive. Physical global sign/charge/color/normalization factors not assessed by this certificate, other terms may cancel; no total E15 grade or coefficient. Signed /root/947_breaking_local.