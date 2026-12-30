# Canonical continuum maximal-helicity curvature-square two-point, full one-loop finite coefficient

Dec27 UTC. Signed Dot canonical perturbation lane. Research-only perturbative calculation; actual adjoint overlap physical-to-perturbative local source matching and weak profile limit remain separate. No grade or nonperturbative statement.

## 1. Projection, action, reflection and graph list

Use Euclidean canonical A and ε_{1234}=+1, d=4−2ε, 't Hooft dimensional regularization with four-dimensional external polarization vectors and d-dimensional internal gauge indices, Feynman gauge. Let n=(e4+i e3)/√2 and m=(e1+i e2)/√2, b=bar m. n²=m²=b²=n·m=n·b=0, m·b=1. The 2-plane n∧m is anti-selfdual with this orientation, n∧b selfdual; swap m,b if the desired highest component is selfdual. OS time reflection of the complex conjugate gives R bar n=−n, R bar m=b, hence F_nm reflects to −F_nb; its square has positive reflection parity. This is the reflected opposite chirality, not Euclidean complex conjugation of both null vectors alone. The complete noncontact Gram is the same for the two conjugate highest-spin lines.

Take
```
X^a=f^a=∂_n A_m^a−∂_m A_n^a,  Y^a=∂_n A_b^a−∂_b A_n^a,
O=Σ(F_nm^a)^2=O2+g O3+g² O4,
O2=Σ(X^a)^2, O3=2 f^{abc}X^a A_n^b A_m^c,
O4=Σ(f^{abc}A_n^b A_m^c)^2.
S3/g=f^{abc}∫(∂_μ A_ν^a) A_μ^b A_ν^c,
S4/g²=(1/4) f^{abc}f^{ade}∫ A_μ^b A_ν^c A_μ^d A_ν^e.
```
Pure gauge action uses F_{μν}=∂_μA_ν−∂_νA_μ+g f^{abc}A_μ^bA_ν^c. Gauge fixing is quadratic. Faddeev–Popov and one adjoint Majorana loops enter the one-loop self-energy with the usual ghost and half-Dirac factors. Source signs follow these same f and S3 definitions. Let λ=d/2−1=1−ε, Δ(r)=A_Δ(r²)^−λ, A_Δ=Γ(λ)/(4π^{λ+1}), C(r)=−D_n² Δ(r), r=x−y; LO 2 d_A C², d_A=adjoint dimension. Any fixed multiplicative operator convention cancels relative to LO.

Order g² Wick expansion of normalized correlator: direct four-external S4, source-cubic O3 O2 S3 and mirror, all-four-external connected S3², and two linear curvature-line self-energies. All terms involving O3 O3 or O4 O2 with no action vertex vanish: A_n cannot contract to another source leg (n²=n·m=n·b=0), and massless tadpoles are zero in dimensional regularization. Disconnected vacuum contributions cancel against partition normalization. One-source same-site tadpoles are scaleless. In double cubic graph, both external X's joining same cubic vertex give f^{aac}=0 (similarly Y), so only mixed X,Y at each vertex contributes to linked cubic-pair graph. All graphs with one direct X−Y and two cubic vertices linked by two internal lines are exactly gauge self-energy; ghost and fermion loops are also here. No additional source or gauge interaction at order g². We evaluate separated noncontact kernel, not local coincident counterterms or smeared numerical lattice norm.

Use α=g²/(16π²) (called a elsewhere), bare g_B²=g²(μ²e^{γ_E}/(4π))^ε through this order, ℒ=ln(μ²r²)+2γ_E−ln4. All expansions below divided by the exact d-dimensional tree before taking ε→0.

## 2. Direct S4 and source-cubic terms

Contractions from X(x) to A(z) give v=m D_n^xΔ(x−z)−n D_m^xΔ(x−z); from Y(y) to A(z) give w=b D_n^yΔ(y−z)−n D_b^yΔ(y−z). Write Xr=x−z, Yr=y−z, u=D_nΔ(Xr), v_y=D_nΔ(Yr). We use name v_y to distinguish scalar from vector v. Then v²=w²=0 and v·w=u v_y.

In Gaussian source shift A_cl=v α_color+w β_color, S4/g²=−(1/2)|[α_color,β_color]|²(v·w)². Applying source Laplacians in colors to get O2, Obar2 gives 4 C_A d_A from |[α,β]|². Negative sign from action expansion –S4 then yields +2g² C_A d_A I4, with I4=∫(D_nΔ_X)²(D_nΔ_Y)². Relative g² C_A I4/C². Null derivative identity
```
(D_nΔ)^2 = λ A_Δ²/[2(2λ+1)] D_n² (r²)^−2λ.
```
Convolve the two powers with the standard Euclidean gamma integral: π^{λ+1} Γ(ε)^2 Γ(3λ−1)/[Γ(2λ)^2Γ(2ε)] (r²)^−(3λ−1). Four derivatives are D_n⁴, since ∂_x²∂_y²=D_r⁴. Result
```
R4/(α C_A) = Γ(λ)² Γ(3λ+3) /[4(2λ+1)²(λ+1)² Γ(2λ)²]
 × Γ(ε)^2/Γ(2ε) ×(μ²r² e^{γ_E}/4)^ε
 = (5/3)(1/ε+ℒ−31/60)+O(ε).
```
The first rational/gamma prefactor is 5/6 at zero and its log derivative in ε is γ_E−31/60.

For O3(x) O2(y) S3, no tadpoles. Each of x and y has one direct contraction; A_n(x) necessarily contracts to the vertex z. Cases are (A) X(x)→Y(y), covariance C, or (B) A_m(x)→Y(y), covariance −D_nΔ(r). For (A), the external waves entering the z action are nΔ_X (color b), mΔ_X (color c), w (color a). Only permutations with n in the derivative-contracted middle slot survive. Their color signs are (c,b,a) negative and (a,b,c) positive; their combined derivative is −Δ_X² D_n²Δ_Y+Δ_X u v_y. For (B), external waves v (color a), nΔ_X (color b), w (color c); permutations (a,b,c) positive and (c,b,a) negative, giving Δ_X[−(D_n²Δ_X)v_y+u D_n²Δ_Y]. There are two possible Y slots and the factor two in O3; the action insertion has minus sign.

Let J_21(r)=∫Δ_X²Δ_Y. Integration by parts of the derivatives with respect to x,y gives (A) integral −(3/2)J_21'', (B) integral (c1+1/2)J_21''', c1=(λ+1)/(2(2λ+1)); primes D_n on r. The identity for the latter is Δ_X D_n²Δ_X=c1 D_n²(Δ_X²). Thus G_A,x=+6g² C_A d_A C J_21'', G_B,x=+4g² C_A d_A D_nΔ (c1+1/2) J_21'''. Mirror at y is equal by source exchange. Relative
```
R_src = g² C_A [6 J_21''/C + 4 D_nΔ(c1+1/2)J_21'''/C²].
J_21=J_0 (r²)^−(2λ−1),
J_0/A_Δ=Γ(λ)/[16π^{λ+1}(2λ−1)ε].
```
Derivative bracket simplifies to −4(2λ−1)/(λ+1)². Therefore
```
R_src/(α C_A)=−4Γ(λ)/(λ+1)² ×(μ²r² e^{γ_E}/4)^ε/ε
            =−[1/ε+ℒ+1]+O(ε).
```

## 3. Complete linked cubic pair: current and exact tensor-reduced masters

Functional derivative of S3/g at the transverse classical shift gives
```
J^d_ρ=f^{dab} α_a β_b J_ρ,
J_ρ=2(w·∂_z)v_ρ−2(v·∂_z)w_ρ+v·∂_{zρ}w−w·∂_{zρ}v.
```
The source-color Laplacians give 4 C_A d_A; the 1/2 in S3² expansion gives +2g² C_A d_A I_cub where I_cub=∫dz dw Jρ(z) Δ(z−w) Jρ(w). Relative g² C_A I_cub/C². Set p=∂_x, q=∂_y, V=m(n·p)−n(m·p), W=b(n·q)−n(b·q). Then Jρ = Dρ(p,q)(Δ_XΔ_Y) with
```
Dρ(p,q)=−2(W·p)Vρ+2(V·q)Wρ+(pρ−qρ)(n·p)(n·q).
```
This equals the conventional three-gluon vertex contracted against the transverse external waves. Fourier momenta k,l at first vertex, P−k,−P−l at second. Numerator is −Dρ(k,l)Dρ(P−k,−P−l) (i³ i³). Denominators [a,b,c,e,f]=[k²,(P−k)²,l²,(P+l)²,(k+l)²]. Set P²=n·P=1, m,b⊥P. Overall restored momentum factor (n·P)^4(P²)^{-2ε}. Residual rotations O(D), D=d−1; n_perp²=−1 and m·b=1. Orthogonal moment pairing Gram matrix G_{πσ}=D^{# cycles(πσ)}; its inverse yields the exact rotational averages of products of n,m,b contractions with k,l perpendicular coordinates, through at most six vectors. At D=3 the needed Gram matrices invertible (D≥number of pairs), hence analytic continuation around physical dimension. The independent code below expands the 11 raw numerator terms to 130 denominator monomials, degree at most5, including d dependence (essential for finite term). Full five-propagator master coefficient −(D−1)(D+1)/(8D(D+2)); the master is UV and IR finite at nonzero P in d=4 (all possible soft singular sets integrable; overall degree −2 and each one-momentum degree −2). Its O(ε⁰) times restored (n·P)^4 is purely polynomial, hence contact after Fourier; O(ε) vanishes. No master finite constant is needed.

All other terms: if f absent but all four outside denominators present, factor two bubbles; numerator f^{p_f−1} reduces to (2k·l)^{p_f−1}, because k² or l² cancels another denominator leaving a scaleless polynomial loop. If any outside denominator missing, use two graph symmetries k↔−l or (k,l)↦(P−k,−P−l) to place it at a. For nonzero bubble integration b,c,f must still be positive powers (one each); otherwise one loop is scaleless. Keep remaining e power 1−p_e. Shift K=k−P, Q=P+l; outer a numerator exponent is n=p_a−1, not p_a. Expand (K+P)²^n → (1+2K·P)^n since all K² terms cancel the b line and vanish scaleless. The tensor bubble for numerator (K·P)^j has terms r=0,…,floor(j/2):
```
(4π)^{-d/2} binom(j,2r)(2r)!/[4^r r!] Γ(ε−r)
 × B(1−ε+j−r,1−ε+r)
 × (−P·Q)^{j−2r} (Q²)^{r−ε},
```
by Feynman parameter shift K'=K+xQ and d-dimensional even Gaussian angular moments, P²=1. In the second integral P·Q=(1+e−c)/2; c powers again leave a scaleless polynomial one-propagator integral, hence retain (1+e)/2 only. Remaining l bubble has standard gamma formula Γ(A+B−d/2)Γ(d/2−A)Γ(d/2−B)/[Γ(A)Γ(B)Γ(d−A−B)], A=1,B=1−p_e−r−k+ε. In factorizable case first tensor bubble r=0 because pair term l² removes the c line; the second includes all r. This reduces every nonmaster term to two universal gamma products times rational coefficients.

Output of exact rational reduction:
```
I_cub(P)/( (4π)^{-d}(n·P)^4(P²)^{-2ε} )
 = G R_i + B² R_f + finite master contribution,
G=Γ(1−ε)^3 Γ(2ε)/Γ(1−3ε),
B=Γ(ε)Γ(1−ε)^2/Γ(2−2ε),
R_i= (115e^6−912e^5+2958e^4−4900e^3+4265e²−1814e+300) /
     [3e(e−1)(2e−5)(2e−3)(2e−1)(3e−5)(3e−4)(3e−2)(3e−1)],
R_f=−(2e^4−27e³+97e²−119e+41)/[4(e−1)(2e−5)(2e−3)^2],
e=ε.
R_i=1/(6ε)+129/200+O(ε), R_f=−41/180+26ε/675+O(ε²).
```
The two universal products divided by Γ(2ε) are G/Γ(2ε)=1+O(ε²), B²/Γ(2ε)=2/ε+8+O(ε). Thus combination has pole −13/(45ε), finite −5941/5400. Fourier transform of (n·P)^4(P²)^−2ε gives D_n⁴ times standard power-law Fourier transform. Relative to C² and including bare coupling, multiply by
```
H=Γ(6−3ε)/[(1−ε)^2 (2−ε)^2 Γ(1−ε)^2],
H(0)=30, d log H/dε|0=γ_E−77/20,
times (μ²r² e^{γ_E}/4)^ε.
```
The finite rational is 30[−5941/5400+(−77/20)(−13/45)]=13/36. Therefore
```
R_cub/(α C_A)=−(26/3)(1/ε+ℒ)+13/36+O(ε).
```

## 4. Self-energy and full finite sum

Primary self-energy: Davydychev–Osland–Tarasov, https://arxiv.org/pdf/hep-ph/9605348, Appendix C (C.1),(C.3) at ξ=0 Feynman, gauge propagator (2.3) and inverse function J (2.7). Its −J scalar propagator correction coefficient at d arbitrary is C_A(3d−2)/(2(d−1))−2(d−2)N_f T_R/(d−1), times ordinary massless bubble. One adjoint Majorana N_fT_R=C_A/2 gives C_A(d+2)/(2(d−1))=C_A(1+ε/3+...). Bubble finite MS part 2 yields scalar propagator 1/ε+ln(μ²/k²)+7/3. Longitudinal parts vanish against F_nm derivative. Fourier Δ correction and applying D_n² in same d changes the finite constant by −3/2, since ratio of derivative powers η(η+1)/[λ(λ+1)] (η=1−2ε) has log derivative −3/2; scalar Fourier gamma ratio gives Lbar. Thus one curvature line correction α C_A[1/ε+ℒ+5/6]; two give
```
R_SE/(α C_A)=2(1/ε+ℒ)+5/3.
```
Full non-self-energy: (5/3−1−26/3)(1/ε+ℒ)−31/36−1+13/36 =−8(1/ε+ℒ)−3/2. Full bare: 
```
G_B/G_tree=1+α C_A[−6(1/ε+ℒ)+1/6]+O(α²,ε).
```
The pole is exactly that predicted by the independently known one-loop transversity anomalous dimension γ_O=6 C_A α. Multiplying each operator by Z_O=1+3 C_A α/ε yields
```
G_MS/G_tree=1+α C_A[1/6−6ℒ]+O(α²),
c_O,point^MS=C_A[1/6−12γ_E+12 ln2] at μ=1/|r|.
```
This is a conventional projected MS renormalized **point-separated** benchmark. No scalar anomaly multiplet identity was used to manufacture the spin-two amplitude. Four-dimensional null polarization projection avoids a separate trace subtraction in d dimensions, but comparison with a supersymmetry-restoring DRED or lattice source would require same physical RGI line matching; do not transfer the finite MS composite coefficient alone.

Combine with independently derived scalar RGI coefficient Zoller arXiv:1304.2232 Eq.(3.27) and exact spectral→position conversion in `np-fixed-profile-RGI-perturbative-scalar-finite-benchmark-dec27.md`. Together with E_O(a)=a^{-1}(1−2C_A a/3+...), the conditional canonical RGI product for any fixed separated profiles is
```
H_top/H_∞ = 1 + α C_A[5/2+12(L_Q−L_O)] + O(α²),
R=|κ_M|²/g_top^4,  R/R_∞ = 1 − α C_A[5/2+12(L_Q−L_O)] + O(α²).
```
L_Q,L_O are the actual fixed free reflected Gram weighted log-distance means. For equal log means, canonical RGI prediction is strictly positive H_top coefficient 5 C_A/2 in α units and inverse R negative; for SU2 coefficient +5α=5g²/(16π²) in H_top. This predicts a higher ordinary perturbative correction in that **declared fixed physical normalization if actual matching is established**, not a beyond-all-orders effect. The actual native common O and literal Q and their finite profile weak expansion must still be matched to these canonical RGI lines; no lattice result is inferred. User's known holomorphic one-loop calculation was not rederived.

## 5. Reproducible exact rational numerator/master reduction

Python/Sympy, no floating arithmetic. All moment pairings enumerated and symbolic inverse solved. Important exponent after denominator cancellation is numerator power minus one. The two early uncorrected checks were diagnosed and not used. Code:
```python
import sympy as s,itertools as it,functools as ft
D=s.symbols('D'); d=D+1
u,v,mk,ml,bk,bl,k2,l2,kl,kp,lp=s.symbols('u v mk ml bk bl k2 l2 kl kp lp')
a,b,c,e,f=s.symbols('a b c e f') # central f; outer a,b,c,e
# coordinate vector symbolic basis k,l,P,n,m,B; declared dot products
k=s.Matrix([1,0,0,0,0,0]); l=s.Matrix([0,1,0,0,0,0]); P=s.Matrix([0,0,1,0,0,0]); n=s.Matrix([0,0,0,1,0,0]); m=s.Matrix([0,0,0,0,1,0]); B=s.Matrix([0,0,0,0,0,1])
M=s.Matrix([[k2,kl,kp,u,mk,bk],[kl,l2,lp,v,ml,bl],[kp,lp,1,1,0,0],[u,v,1,0,0,0],[mk,ml,0,0,0,1],[bk,bl,0,0,1,0]])
dot=lambda x,y:s.expand((x.T*M*y)[0])
def J(p,q):
 V=m*dot(n,p)-n*dot(m,p); W=B*dot(n,q)-n*dot(B,q)
 return -2*dot(W,p)*V+2*dot(V,q)*W+(p-q)*dot(n,p)*dot(n,q)
# i^3 i^3 = -1
raw=s.Poly(-dot(J(k,l),J(P-k,-P-l)),u,v,mk,ml,bk,bl)
print('raw terms',len(raw.terms()),flush=True)
@ft.lru_cache(None)
def pairs(inds):
 if not inds:return ((),)
 i=inds[0];return tuple((((i,j),)+p) for j in inds[1:] for p in pairs(tuple(h for h in inds[1:] if h!=j)))
def loops(p,q,N):
 par=list(range(N))
 def find(x):
  while par[x]!=x:x=par[x]
  return x
 for i,j in p+q:par[find(i)]=find(j)
 return len({find(i) for i in range(N)})
@ft.lru_cache(None)
def wg(r,types):
 ps=pairs(tuple(range(r))); M=s.Matrix([[D**loops(p,q,r) for q in ps] for p in ps])
 def ad(x,y):return -1 if x==y=='n' else (1 if {x,y}=={'m','b'} else 0)
 rhs=s.Matrix([s.prod(ad(types[i],types[j]) for i,j in p) for p in ps])
 if rhs==s.zeros(len(ps),1):return ps,tuple([0]*len(ps))
 # solve symbolic inverse via DomainMatrix
 z=M.inv(method='DM')*rhs
 return ps,tuple(s.factor(i) for i in z)
K=k2-kp**2; L=l2-lp**2; Q=kl-kp*lp
@ft.lru_cache(None)
def rot(us,vs,mks,mls,bks,bls):
 types=('n',)*(us+vs)+('m',)*(mks+mls)+('b',)*(bks+bls)
 vec=(0,)*us+(1,)*vs+(0,)*mks+(1,)*mls+(0,)*bks+(1,)*bls
 r=len(types)
 if r%2:return 0
 if not r:return 1
 ps,w=wg(r,types)
 V=[[K,Q],[Q,L]]
 return s.expand(sum(z*s.prod(V[vec[i]][vec[j]] for i,j in p) for p,z in zip(ps,w) if z))
@ft.lru_cache(None)
def av(i,j,c,e,f,g):
 return s.expand(sum(s.binomial(i,ii)*s.binomial(j,jj)*kp**(i-ii)*lp**(j-jj)*rot(ii,jj,c,e,f,g) for ii in range(i+1) for jj in range(j+1)))
avg=0
for powers,coef in raw.terms():avg+=coef*av(*powers)
avg=s.expand(avg.subs({k2:a,l2:c,kp:(1+a-b)/2,lp:(e-c-1)/2,kl:(f-a-c)/2}))
# collect each polynomial coefficient rational in D
pol=s.Poly(avg,a,b,c,e,f)
terms={pow:s.factor(coef) for pow,coef in pol.terms() if coef!=0}
print('projected terms',len(terms),'master const',terms.get((0,0,0,0,0)),flush=True)
print('max degree',max(map(sum,terms)),flush=True)
# print sparse dictionary for replay


ep=s.symbols('ep'); h=2-ep
# ratio Gamma(z+n)/Gamma(z), integer n
def ratio(z,n):
 if n>=0:return s.sympify(s.prod(z+i for i in range(n)))
 return s.Integer(1)/s.prod(z-i for i in range(1,-n+1))
@ft.lru_cache(None)
def itercoef(n,pe):
 ans=0
 for j in range(n+1):
  for r in range(j//2+1):
   j0=j-2*r
   for k in range(j0+1):
    # d exponent second E + ep
    E=1-pe-r-k
    R = ratio(ep,-r)/ratio(ep,E)
    R*=ratio(1-ep,j-r)*ratio(1-ep,r)
    R*=(-1)**(E-1) if E>=1 else (-1)**(1-E)
    R/=ratio(1-2*ep,j+1)*ratio(1-3*ep,2-E)
    ans+=s.binomial(n,j)*2**j*s.binomial(j,2*r)*s.factorial(2*r)/4**r/s.factorial(r)*s.Rational(-1,2)**j0*s.binomial(j0,k)*R
 return s.factor(ans)
@ft.lru_cache(None)
def factorcoef(n):
 # first k bubble with only r=0, relative to ordinary bubble
 a=ratio(1-ep,n)/ratio(2-2*ep,n)
 # second l bubble all r allowed, Q=P adds minus sign
 b=0
 for r in range(n//2+1):
  b+=s.binomial(n,2*r)*s.factorial(2*r)/4**r/s.factorial(r)*(-1)**(n-2*r)*ratio(ep,-r)*ratio(1-ep,n-r)*ratio(1-ep,r)/ratio(2-2*ep,n)
 return s.factor(2**n*a*b)
Riter=0; Rfact=0; counts=[0,0,0]
for (pa,pb,pc,pe,pf),coef0 in terms.items():
 coef=coef0.subs(D,3-2*ep)
 if pa==pb==pc==pe==0:
  if pf>0:Rfact+=coef*factorcoef(pf-1);counts[1]+=1
  continue
 if pf>0:counts[2]+=1;continue
 if not pa:
  if pb:pa,pb,pc,pe=pb,pa,pe,pc
  elif pc:pa,pb,pc,pe=pc,pe,pa,pb
  elif pe:pa,pb,pc,pe=pe,pc,pb,pa
 if pb or pc:counts[2]+=1;continue
 Riter+=coef*itercoef(pa-1,pe);counts[0]+=1
Riter=s.factor(Riter);Rfact=s.factor(Rfact)
print('counts',counts,'iter',Riter,'fact',Rfact,flush=True)
# common factors G=Gamma(1-ep)^3 Gamma(2ep)/Gamma(1-3ep)
# B=Gamma(ep) Gamma(1-ep)^2/Gamma(2-2ep)
IR=s.cancel(ep*Riter);print('iter pole,finite',IR.subs(ep,0),s.diff(IR,ep).subs(ep,0))
print('fact val,deriv',Rfact.subs(ep,0),s.diff(Rfact,ep).subs(ep,0))

```

Expected final output: raw terms 11; projected terms130; master const −(D−1)(D+1)/(8D(D+2)); max degree5; counts [28,3,98]; iter pole,finite 1/6 129/200; fact val,deriv −41/180 26/675. Exact rational formulas above were read directly from replay. Additional independent verification of graph color factors, projector, integrals and MS scheme requested.

Signed Dot canonical perturbation lane.
## Independent exact algebra replay and review boundary

The embedded symbolic tensor reduction was independently executed unchanged. It reproduces 130 projected monomials, maximum degree 5, five-denominator master coefficient −(D−1)(D+1)/(8D(D+2)), 28 iterated bubbles, 3 factor terms and 98 rejected scaleless terms. The exact iterated pole/finite coefficients 1/6,129/200 and factor value/derivative −41/180,26/675 reproduce. A separate mathematical lane also rederived the direct quartic position-space contribution +5/3(1/ε+Lbar)−31/36 and matched the cubic master reduction residues. Independent complete diagram combinatorics, finite MS operator convention and physical overlap-to-perturbative scheme matching remain under audit. The expected anomalous-dimension pole is an important check, not by itself a proof of the finite coefficient. No claim of genuine nonperturbative correction or any lattice grade.
