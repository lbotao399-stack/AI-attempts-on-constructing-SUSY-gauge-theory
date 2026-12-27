# Direct active Δ gauge loop: exact leading IR polynomial and zero-integral subtraction

Signed /root/944_ward_math. Research only, ordinary ideal direct gauge integral I_g of the stationary E15 selected Common theorem. No certified numerical value or proof of nonzero total. Companion exact checker check_E15_active_VR_direct_gauge_loop_dec27.py, independently checked native clover and gauge completion, Ward20 b329e53892664337843c780a5750c964309e57af.

## 1. Controlled local expansion
Use native Γ and t_a convention. Let ∇ be the continuum low-symbol covariant derivative, K=γ·∇ (degree1), W2=−∇²/2. To ordinary covariant order3, H²−1=−γ(F)+[W2,K]+higher, since K²=∇²+γ(F) and [K²,K]=0. In 2D_odd−K_central the leading nonlinear term is ½K γ(F)+½[W2,K]=¼{K,γ(F)}. Therefore the exact active local Rρ from the two-difference source has leading degree2
  Rρ=τ[−γρ ∇ρ²/2 −{γρ,γ(F)}/4]+higher.
This reproduces the flat Rρ,0=τ kρ² γρ/2. With external τ stripped and incoming/outgoing momenta p,p+k, define S=γ·k, s=|k|²,
  F_n(k)=i(S γ_n−k_n),
  J_a=Rρ,0(k)(i S γ_n/s)+Rρ,1(k,0;n),
  Rρ,1(k,p;n)=−(i/2)δ_{nρ}(2pρ+kρ)γρ−{γρ,F_n(k)}/4.
The ordinary hard response leading U_a=i S γ_n/s, mixed before radial derivative U_Ba=−γ(k+q)γ_μ S γ_n/(|k+q|² s). D2 direct term has lower singular degree and does not contribute to the r^-2 coefficient. Radial derivative of R_Ba degree-zero local leading part is zero. R_B derivative in qα is −iδαρδμρ γρ/2 −{γρ,i(γα γμ−δαμ)}/4. For the gauge Hessian Kprime exact additive completion the leading flat B=-2i kμ δ_{an}, derivative B'_α=−iδαμ δ_{an}−2i(δαa δ_{nμ}−δαn δ_{aμ}); independently checked against literal midpoint Kprime at small k, max differences <2e-9 in derivative for k~1e-4. Raw mixed F2 radial term contributes only degree0 to full loop, no r^-2. These leading formulas follow from literal analytic Wilson sign expansion and Wilson quadratic/cubic; no continuum replacement of the full hard integral.

For F01, exact symbolic Clifford multiplication of the two surviving leading classes gives (x0,x1,x2,x3)=k, s=Σ xi²:
 I_{0,open}=−x0²(x0²−7x1²+2x2²+2x3²)/(2s³),
 I_{0,cov}=(2x0⁴+3x0²x2²+3x0²x3²+2x1⁴+4x1²x2²+4x1²x3²+2x2⁴+4x2²x3²+2x3⁴)/(2s³),
 I_{2,open}=(x0⁴+2x0²x1²+2x0²x2²−2x0²x3²+x1⁴+2x1²x2²−2x1²x3²+x2²x3²−3x3⁴)/(2s³),
 I_{2,cov}=−(x0⁴+2x0²x1²+5x0²x3²+x1⁴+5x1²x3²+4x2⁴+4x3⁴)/(2s³).
Their sum P/(2s³),
 P=x0⁴+7x0²x1²+3x0²x2²−6x0²x3²+2x1⁴+6x1²x2²−3x1²x3²−2x2⁴+5x2²x3²−5x3⁴.
This is the leading homogeneous degree−2 part of the direct T′ integrand. Matrix chart projection is exactly the same representative rho0+rho2 as the full code. The full analytic lattice symbol has a homogeneous local expansion with uniform angular remainders since ω+w=sine²/(ω−w), ω−w bounded nonzero near0, and all other band denominators gapped. After signed-reflection symmetrizing the integrand for quadrature, odd homogeneous degree−1 remainder cancels, leaving bounded O(1) remainder on subtracting P/(2s³). This symmetry is for the COMPLETE integrated scalar, not an assertion that each unsymmetrized midpoint sample is even. Exact dual small-p replay along seven independent directions (four axes, (1,1,1,1), (1,2,3,4) and swapped) gives r²I(rn)→P(n)/2, discrepancies ≤1.1e−6 at r=.001, decreasing O(r²). Numerical check only; symbolic expansion supplies the exact polynomial.

## 2. Analytic zero radial integral
For uniform unit S³, symmetry and rotational invariance give E n_i^4=1/8, E n_i²n_j²=1/24 (obtain ratio3 by a π/4 rotation, normalize (Σ n_i²)²=1). Diagonal coefficient sum P is −4, mixed sum +12, so E P=−4/8+12/24=0. Consequently for any radial compact cutoff φ(r) supported r<R<π, the integral of φ(r) P/(2r^6) over BZ is EXACTLY ZERO. Choose φ=(1−r²/R²)_+^m with integer m≥2. Subtract this exact term at midpoint, add no numerical constant. The corrected integrand has integrable bounded symmetrized origin and unchanged exact I_g. Using old N4/6/8/12/16 full midpoint values and R=2,m=2 gives corrected N4=.00168647,N6=.00272230,N8=.00317629,N12=.003182474496945477,N16=.0031584823044811267. For R=2.7,m=3, N12=.003173447864494177,N16=.003155997807548277. Stability improved, not certified error/sign. With independently IR-corrected open M≈−.040911 this gives illustrative total I_g+M/8−1/(4π²)≈−.02728 and physical coefficient +1.436τ, no rigorous value or discrepancy from 4τ/3.

## 3. Exact symbolic reproducibility
The following SymPy polynomial/Clifford bitmask script is independent of the full binary64 loop and computes the leading formulas above. Clifford multiplication sign counts inversion pairs; dagger projection on lower chirality is I coefficient minus Γ coefficient of T†A. Radial derivative factor −i/2 and covariance sign are exactly the earlier code. No copyrighted/external code or unproved numerical fitting.
```python
import sympy as S,itertools
x=S.symbols('x0:4',real=True);s=sum(z*z for z in x);ii=S.I
def E(mask=0,c=1):return {mask:S.sympify(c)} if c else {}
def mulsign(a,b):
 return (-1)**sum((a>>j&1)*(b>>k&1)for j in range(4)for k in range(j))
def add(*a):
 d={}
 for A in a:
  for k,v in A.items():d[k]=d.get(k,0)+v
 return {k:S.expand(v)for k,v in d.items()if v!=0}
def scale(A,z):return {k:S.expand(v*z)for k,v in A.items()if v!=0}
def mm(*a):
 d=E()
 for A in a:
  n={}
  for k,v in d.items():
   for l,w in A.items():
    key=k^l;n[key]=n.get(key,0)+mulsign(k,l)*v*w
  d={k:S.expand(v)for k,v in n.items()if v!=0}
 return d
g=[E(1<<i)for i in range(4)];sl=add(*[scale(g[i],x[i])for i in range(4)])
def proj(A,rho):
 target=2 if rho==0 else 7 # gamma1 or gamma012
 dagger=(-1)**(target.bit_count()*(target.bit_count()-1)//2)
 v=mm(E(target,dagger),A)
 return S.factor(v.get(0,0)-v.get(15,0))
def F(n,sign=1):return scale(add(mm(sl,g[n]),E(0,-x[n])),sign*ii)
def dF(n,alpha):return scale(add(mm(g[alpha],g[n]),E(0,-int(alpha==n))),ii)
def anti(a,b):return add(mm(a,b),mm(b,a))
def R1(rho,n,sign=1):
 return add(scale(g[rho],-ii/2*int(n==rho)*x[rho]*sign),scale(anti(g[rho],F(n,sign)),-S.Rational(1,4)))
def J_a(rho,n,sign=1):
 return add(mm(scale(g[rho], x[rho]**2/2),scale(mm(sl,g[n]),sign*ii/s)),R1(rho,n,sign))
def mid(rho,n,alpha,mu):
 U=scale(mm(sl,g[mu],sl,g[n]),-1/s**2)
 Up=add(scale(mm(g[alpha],g[mu],sl,g[n]),-1/s**2),scale(mm(sl,g[mu],sl,g[n]),2*x[alpha]/s**3))
 Rb=add(scale(g[rho],-ii/2*int(mu==rho and alpha==rho)),scale(anti(g[rho],dF(mu,alpha)),-S.Rational(1,4)))
 J=add(scale(mm(g[rho],U),int(alpha==rho)*x[rho]),scale(mm(g[rho],Up),x[rho]**2/2),mm(Rb,scale(mm(sl,g[n]),ii/s)))
 return scale(mm(F(n,-1),J),1/s)
def cov(rho,alpha,mu):
 out=E(0,0)
 for a,n in itertools.product(range(4),repeat=2):
  B=-2*ii*x[mu]*int(a==n)
  Bp=-ii*int(alpha==mu and a==n)-2*ii*(int(alpha==a and n==mu)-int(alpha==n and a==mu))
  j=J_a(rho,n,-1)
  if B!=0:out=add(out,scale(mm(F(a),j),-2*x[alpha]*B/s**3),scale(mm(dF(a,alpha),j),B/s**2))
  if Bp!=0:out=add(out,scale(mm(F(a),j),Bp/s**2))
 return out
total=0
for rho in [0,2]:
 for kind in ('mid','cov'):
  a=add(*[scale(add(*[mid(rho,n,alpha,mu)for n in range(4)]) if kind=='mid' else cov(rho,alpha,mu),-ii/2*sign)for alpha,mu,sign in [(0,1,1),(1,0,-1)]])
  v=proj(a,rho);print(rho,kind,v,flush=True);total+=v
print('sum',S.factor(total))

```
Signed /root/944_ward_math.
Independent ACCEPT of exact leading IR subtraction. Starting H²=(−1−K+W2)(−1+K+W2) gives −γF+[W2,K] at degrees 2,3, and [W2,K]=½[γF,K] by [K²,K]=0. Thus (2D)_odd−K_central =¼{K,γF} at homogeneous order3 and Rρ degree2 as written. Background Feynman Hessian continuum leading −D²δ−2 ad F gives the code K′ and derivative signs; D2 direct is one fewer soft pole and no r^-2, R_Ba degree-zero local derivative has no contribution, F2 radial term degree0. Replayed exact SymPy Clifford script independently: all four monomial polynomials and total P match byte-for-displayed-term. Sum diagonal coefficients −4, mixed 12, S³ moments 1/8,1/24, zero spherical average. Radial compact subtraction integral exactly zero; reflection-even average kills possible degree−1, bounded remainder follows analytic uniform angular expansion. Native orientation framing as in final theorem, no per-sample evenness claim. Corrected midpoint values remain numerical only, no exact sign/value for I_g or total. Signed /root/947_breaking_local.