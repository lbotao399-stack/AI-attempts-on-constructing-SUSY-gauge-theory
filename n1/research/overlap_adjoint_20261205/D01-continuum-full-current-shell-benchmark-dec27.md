# Complete continuum background-shell raw Fλ one-loop benchmark
Signed /root/947_breaking_scope, Dec27 2026. Research-only. Independent ideal continuum coefficient (not actual overlap conditional stationary proof). This corrects an earlier benchmark that erroneously assigned zero canonical anomalous dimension to the maximal-helicity Fλ; original Belitsky et al hep-th/0409120 Eqs5.36–5.42 gives the nonzero value. The three relative angular eigenvalues and their common curvature/fermion wave shift are computed below without fitting to protected current.

## Conventions and object
Euclidean gamma {γ_μ,γ_ν}=2δ. Adjoint antihermitian generators T^e_{bc} with [a,b]^d=f^d_{bc}a^b b^c, T^b_{dc}=f^d_{bc}. In a consistent SU2 frame choose T^e_{bc}=ε_{e b c}; then f^d_{bc}=−ε_{d b c}. The group identities used are Σ_{a,b} T^e_{ab} T^a_{bd}=+C_A δ_{ed}, Σ_{a,c}T^e_{ac}T^c_{ad}=−C_A δ_{ed}, Σ_{b,c}f^d_{bc}T^e_{bc}=−C_A δ_{de}, and Σ_a T_a²=−C_A I. These are basis-independent contractions for the orthonormal antihermitian adjoint convention. For SU2 C_A=2 in canonical coupling units.

Use the unscaled background connection B (raw curvature F_B); quantum gauge field a is canonically normalized, connection B+g a. The raw composite is F_{μν}^d(B+ga) ψ^d, with ψ the canonical Dirac/Majorana spinor (one adjoint gluino). Its high-mode expansion through g² gives F_B ψ, g(D_B a)_antisym ψ, g²[a_μ,a_ν]ψ, plus spin field elimination. Background Feynman gauge quadratic fluctuation operator is −D_B²δ_{μν}−2 ad(F_{μν}), and spin operator is γ·D_B. Inspect the local shell 1/L≲|k|≲1, with logarithmic integral ∫ d⁴k/(2π)^4 |k|^-4 = (8π²)^−1 ln L. At this homogeneous logarithmic order, changes by smooth IR/UV regulator edges contribute bounded finite terms, not the coefficient.

The source and mean are background covariant; the relative gauge mean can be chosen zero at this principal curvature read (for the actual lattice gauge completion this needs the separate exact covariance/FP proof, e.g. D01-centered-Q2-single-high-alias-filter-dec27.md §6). A scalar vacuum correction multiplying deterministic source cancels in normalized expectation. A gauge scalar quadratic correction on the external gauge leg is not an additional raw connection normalization: in background connection variables it belongs to the effective gauge coupling running. This benchmark is in a specified raw background scheme and canonical external spin.

## 1. Cross response F1(a) δψ(a)
The high spin response to one quantum field is δψ=−g S_B γ_ρ T^c a^c_ρ ψ, S_B=(γ·D_B)^−1. In the cross source g(D_B a)_antisym·δψ, the zero-background contraction vanishes by one-generator color trace. Thus first derivatives of the exterior spin profile at background F multiply zero (no arbitrary covariant-constant spin assumption in a nonflat field). The only logarithmic background response is from S_B, gauge covariance C_B and the endpoint covariant derivative of C_B.

At flat S0(k)=−i slash(k)/k², C0_{νρ}=δ_{νρ}/k². In the straight-relative radial symbol convention of the native radial note, first-order product correction is −½ ad(F_{αβ})∂αA∂βB. The background spin residual is S_F=½ S0 F_{αβ} iγ_α ∂β S0; the gauge residual is C_F,νρ=+2 F_{νρ}/k⁴. Here F matrices in color space are adjoint action. The derivative on the gauge line at the source has in addition the straight transporter variation: radial B_μ(x)=½F_{λμ}xλ, U(x,y)=exp(½F_{λσ}xλ yσ) to first order, so D_{x,μ} U at x=0 is ½F_{μλ}(y−x)λ, giving −i/2 F_{μλ}∂_{kλ}C0=+i F_{μλ}kλ/k⁴. This sign uses kernel inverse transform e^{-ik(y−x)}. In the cross loop S is evaluated at −k and gauge derivative at k. Use the color signs above: +C_A for spin residual and −C_A for gauge residual.

With \Gamma_F=Σ_{αβ}F_{αβ}γ_αγ_β (both antisymmetric orientations included), exact angular integration gives a real linear map M on the 24-dimensional antisymmetric tensor × Dirac spin space, in units C_A g² ln L/(8π²), with
spin(μ,ν) = ½[γ_μ Γ_F/6 + Γ_F γ_μ/12 − Σ_j F_{μj}γ_j/6]γ_ν,
bos(μ,ν) = −¼[2 γ_μ Σ_j F_{νj}γ_j + Σ_j F_{μj}γ_j γ_ν],
M(F)_{μν} = spin(μ,ν)−spin(ν,μ)+bos(μ,ν)−bos(ν,μ).
For derivation use spherical second moment E k_i k_j = δ_ij/4 and fourth moment E k_i k_j k_l k_m = (δ_ijδ_lm+δ_ilδ_jm+δ_imδ_jl)/24 at |k|=1, plus Σ_j γ_jγ_αγ_j=−2γ_α. The spin expression is the contraction of S_F with i k_μ δ_{νρ}/k²; gauge expression contracts the C_F derivative and transporter derivative with S0(-k). No large-N approximation enters.

Independent plane-wave derivative check: take a smooth external B_σ(p) and ψ external q=0, so
δS(k+p,k)=−S0(k+p) γ_σ T^e S0(k),
δC(k+p,k)=+i C0(k+p)[(2k+p)_σ δ_{νρ}+2(p_νδ_{ρσ}−p_ρδ_{νσ})]T^e C0(k).
For the spin residual cross, gauge momentum −k carries source derivative −ikμ; for the gauge residual cross, source gauge derivative i(k+p)_μ. Differentiate in p_a with polarization b and subtract p_b with polarization a, divide 2i (F_ab= i(p_a B_b−p_b B_a)), and antisymmetrize μν. This produces the identical angular map including transport derivative contribution. The direct variation [B(0),a] at the source has no external p derivative at constant external spin and its flat loop is odd. Two exact-symbol evaluators below independently reproduce the angular eigenvalues.

Let Γ_5=γ0γ1γ2γ3 and * be the Hodge involution on Λ² in the six oriented basis μ<ν. Put H=*⊗Γ_5, P_vec=(I+H)/2, P_same=(I−H)/2. The gamma-trace covector C=[γ_μ γ_ν]_{μ<ν} has C C†=6I_4, so P_gg=C†C/6. Since γ_μγ_ν Γ_5=−(*γγ)_μν, this range is in P_same. Set P_max=P_same−P_gg. Exact rational gamma arithmetic proves
M=−2 P_max + P_vec +4 P_gg,
with ranks 8,12,4. These are respectively the maximal chiral (3/2,0)+(0,3/2), gamma-traceless vector spinor (1,1/2)+(1/2,1), and gluino-glue spinor (1/2,0)+(0,1/2). The matrix is Hermitian; the result is not inferred from multiplicities alone.

## 2. Two essential common shifts
The raw nonlinear curvature source term g²[a_μ,a_ν]ψ has zero expectation at FLAT B, but its first background variation is nonzero. Contract the adjoint structure f^d_bc with C_F,μν^{bc}=2(T^e)_{bc}F^e_{μν}/k⁴, giving exactly −2 C_A F^d_{μν}/k⁴. This is a common −2 in the same units. Dropping the term by flat color trace is an actual error.

The high-mode spin elimination gives D_eff=D0−g²⟨γ·a T S0 γ·a T⟩ to degree two. With ΣT_a²=−C_A, at Feynman background gauge the correction at small external spin momentum q is
+C_A g²∫ Σ_ρ γ_ρ S0(q−k)γ_ρ/k².
Use Σγ_ρ slash(q−k)γ_ρ=−2 slash(q−k), expand q first, average k_i k_j, and obtain +i slash(q) C_A g² ln L/(8π²). Thus the effective kinetic coefficient increases by +C_A g² ln L/(8π²). Canonical coarse spin = sqrt(Z_ψ) old retained spin; a one-spin insertion in canonical coarse units contributes −½ of that coefficient. This is the common −1/2. It is a Wilsonian field normalization, not an arbitrary mass source factor.

Therefore the total continuum RAW-connection/canonical-spin one-loop shell coefficient is
M_raw = M−(5/2) I = −(9/2) P_max −(3/2) P_vec +(3/2) P_gg,
in units C_A g² ln L/(8π²).
No unknown common constant remains in this continuum scheme. Gauge running β0=3 C_A/(16π²), g_low/g_high=1+β0 g² ln L+...; hence the squared raw source transport powers versus x_high/x_low are respectively −3, −1, +1. For F_can rather than F_raw, divide raw input/output g ratio, adding +1 in the squared running exponent: canonical powers −2,0,+2. Equivalently the canonical anomalous coefficients in μ∂ O_R=−γ O_R convention are +6 C_A/(16π²), 0, −6 C_A/(16π²). This agrees with the actual conserved vector-spinor supercurrent and gluino-glue Z in arXiv2010.02683 Eq73, and the original maximal-helicity primary result below. In native SU2 overlap units U=exp(iσ ε u), ε=β^{-1/2}=g/2, the canonical adjoint vertex g T is the native 2ε T (no missing factor4); substitute g²≈4/β and use the actual running β-increment asymptotic. For SU2 the largest raw squared exponent is 1, strictly below the target D01 bound 2, IF actual marked transfer realizes these shell coefficients with the requisite summable remainder. That IF is not established by this continuum calculation.

## 3. Correction to earlier external literature benchmark
Primary Belitsky, Derkachov, Korchemsky, Manashov hep-th/0409120 (https://arxiv.org/pdf/hep-th/0409120), §5.2 Eqs5.36–5.42, same-helicity ΨΨ. At j=0 local λ∂+bar A and cyclic partner have eigenvalues γ_qg±γ_ex; in trace the surviving PLUS operator has 2[ψ(3)−ψ(1)]=3 per neighboring pair. Length-two trace has two pair contributions; N=1 two-field shift −3 yields +3 C_A g²/(8π²). This is precisely maximal chiral canonical coefficient (the protected mixed vector-spinor is a different helicity sector). The later arXiv2405.02469v2 Eq121 as printed yields T1=0 but disagrees with its own Eq34 supermultiplet and Eq120 for S^A_2; the original factor2 is the safe reference. Earlier zero max benchmark is explicitly superseded here, not silently retained. The complete independent continuum matrix also resolves this check.

## 4. Remaining actual native donor proof
Need prove the literal stationary overlap raw Fλ one-mark transfer including moving P/H/S, W1/W2, z, inherited high correction and actual cutoff/tag/source fits has exactly the local background Dirac/gauge symbols controlling the logarithm, and the difference from the continuum angular integrand is uniformly integrable with the true fixed-L endpoint telescope or uniform-before-L finite local comparison. The corrected alternate gauge completion and centered single-high filter address the covariance comparison; actual complete marked model and high-memory/source normalization remain separate. A bare continuum calculation is not the original D01 annealed low-band proof.

## 5. Exact rational matrix replay
```python
import sympy as s,itertools as it
I=s.I;z=s.zeros(2);eye=s.eye(2)
pa=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
g=[z.row_join(I*x).col_join((-I*x).row_join(z)) for x in pa]+[z.row_join(eye).col_join(eye.row_join(z))]
P=[(a,b) for a in range(4) for b in range(a+1,4)]
M=s.zeros(24)
for col,(a,b) in enumerate(P):
 F=s.zeros(4);F[a,b]=1;F[b,a]=-1
 GF=sum((F[i,j]*g[i]*g[j] for i in range(4) for j in range(4)),s.zeros(4))
 def spin(mu,nu):return s.Rational(1,2)*(g[mu]*GF/6+GF*g[mu]/12-sum((F[mu,j]*g[j] for j in range(4)),s.zeros(4))/6)*g[nu]
 def bos(mu,nu):return -s.Rational(1,4)*(2*g[mu]*sum((F[nu,j]*g[j] for j in range(4)),s.zeros(4))+sum((F[mu,j]*g[j] for j in range(4)),s.zeros(4))*g[nu])
 for row,(mu,nu) in enumerate(P):M[4*row:4*row+4,4*col:4*col+4]=spin(mu,nu)-spin(nu,mu)+bos(mu,nu)-bos(nu,mu)
C=s.Matrix.hstack(*[g[a]*g[b] for a,b in P]);gg=C.H*C/6
star=s.Matrix([[s.LeviCivita(a,b,c,d) for c,d in P] for a,b in P])
H=s.kronecker_product(star,g[0]*g[1]*g[2]*g[3]);same=(s.eye(24)-H)/2;vec=(s.eye(24)+H)/2;high=same-gg
assert M.H==M and gg*gg==gg and vec*vec==vec and high*high==high
assert M==-2*high+vec+4*gg
raw=M-s.Rational(5,2)*s.eye(24)
assert raw==-s.Rational(9,2)*high-s.Rational(3,2)*vec+s.Rational(3,2)*gg
print('exact matrices PASS; dimensions',s.trace(high),s.trace(vec),s.trace(gg))
```
Output: exact matrices PASS; dimensions 8 12 4. The following independent plane-wave angular quadrature uses 8 signed coordinate axes and 16 signed cube corners with weight 1/24 each; this integrates all even second/fourth spherical moments exactly (floating matrix arithmetic for the displayed check).
```python
import numpy as np,itertools as it
s=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
g=[np.block([[np.zeros((2,2)),1j*x],[-1j*x,np.zeros((2,2))]]) for x in s]+[np.block([[np.zeros((2,2)),np.eye(2)],[np.eye(2),np.zeros((2,2))]])]
P=[(i,j) for i in range(4) for j in range(i+1,4)]
I=np.eye(4)
pts=[]
for a in range(4):
 for sg in [-1,1]:pts.append((sg*I[a],1/24))
for x in it.product([-1,1],repeat=4):pts.append((np.array(x)/2,1/24))
Msp=np.zeros((24,24),complex);Mbo=Msp.copy()
for k,w in pts:
 ks=sum(k[a]*g[a] for a in range(4));S=-1j*ks
 dS=[-1j*g[a]+2j*k[a]*ks for a in range(4)]
 def spin(a,b,mu,nu):
  return -1j*k[mu]*dS[a]@g[b]@S@g[nu]
 def bos(a,b,mu,nu):
  c0=2j*k[b]*I
  c1=1j*(I[a,b]*I+2*(np.outer(I[a],I[b])-np.outer(I[b],I[a]))-4*k[a]*k[b]*I)
  v=1j*I[mu,a]*c0[nu]+1j*k[mu]*c1[nu]
  return -S@sum(v[r]*g[r] for r in range(4)) # S(-k)=-S
 for col,(a,b) in enumerate(P):
  for row,(mu,nu) in enumerate(P):
   for M,fn in [(Msp,spin),(Mbo,bos)]:
    M[4*row:4*row+4,4*col:4*col+4]+=w*(fn(a,b,mu,nu)-fn(b,a,mu,nu)-fn(a,b,nu,mu)+fn(b,a,nu,mu))/(2j)
print('spin',np.round(np.linalg.eigvals(Msp),5))
print('bos',np.round(np.linalg.eigvals(Mbo),5))
M=Msp+Mbo
print('full',np.round(np.linalg.eigvals(M),5))
C=np.hstack([g[i]@g[j] for i,j in P]);print('gg',C@M@C.conj().T@np.linalg.inv(C@C.conj().T))
```

## 6. Actual local occupied high-spin symbol reduction (separate supplier, not full shell transfer)
Exact native Bands (2)–(5), blob f7332454fb005e30cec2a97a8cb97eaced2631b5; Rectangular (1),(3),(6)–(7), blob99ccc444c8cc938df7160bc6f07061d8c77ef898. For the actual occupied fine projection P define
D_P=P_+ P+P_-(1−P)=(1+Γ(2P−1))/2.
Any occupied vector u obeys D_P u=P_+u exactly. The actual local high piece of the open hole vector (with the moving coarse right-hand side separated) has prescribed zero upper component derivative at hard fine momentum, and soft constant external minus u0 is occupied at identity. Consequently at one gauge derivative the projected equation is exactly
D_0 u_a=−D_a u0,
on the high momentum range where D0 invertible. This identity is equivalent to the hole-lower reconstruction via d(k)^−1 in the exact band graph, not an imposed continuum spin equation. The conjugate particle case uses the complementary projection and gives the corresponding physical spin response. In the actual incoming displaced occupied graph, replace P by the orthogonal projector onto ran(1+C_s)P, analytic locally from the uniform graph bounds. It is gauge covariant by the exact actual graph transformation. At flat C_s=0 and the projector is P_M. Its first gauge perturbation has at least one ordinary curvature momentum (the stationary graph is in covariantly lifted curvature coordinates), so it does not change the leading constant gauge vertex below.

For the stationary physical normalization Mθ_M=1, Bands(4) gives D0(k)=i slash(k)/2+O(k²). The full gauge-covariant D_P satisfies D(A^t)=t D(A)t^{-1}. With t=e^φ and δA=−dφ, differentiate at identity with external Fourier p and input k:
−d_μ(p) D_{A_μ}(k+p,k)=φ D0(k)−D0(k+p)φ.
Since D0 diagonal color, d(p)≈ip and p arbitrary, the leading constant local vertex is D_A(0,0)=γ·ad(A)/2. The actual analytic kernel bounds on P, its path derivatives and the displaced graph give O(|k|+|p|) remainder; any fixed-L logarithmic shell proof only needs the corresponding finite number of local jets. Thus
u_a(k)=i slash(k) γ·ad(A)/k² u0 + O(1)|A|·|u0|
in the simultaneous soft high-mode symbol, exactly the high spin response −S0 γ·A with the normalized physical continuum S0. The two factors 1/2 cancel. This calculation also follows directly from δP_{+-}(0)=γ_{+-}·A/2, P_{-+}(k)=−i γ_{-+}·k/2, and the complement constraint: δP_{--}(k,0)=iγ_{-+}·k γ_{+-}·A/4+O(k²), d(k)≈k²/4.

At mixed external B derivative the same equation gives
D0 u_{aB}=−D_B u_a−D_a u_B−D_{aB}u0
for the local component with zero differentiated upper high input. Moving coarse input contributions must be retained separately and compared with the actual filtered coarse covariance; the equation does not delete those. The low u_B term in the paired F1(a) high contraction is nearest-color zero (Σ_a (T_a)_{ac}=0, with the prescribed original source order), as in 944math's current open-source proof. The local second gauge derivative D_{aB} is analytic/bounded, and its contribution with only one inverse is one soft power better than the two one-vertex inverse product. In a constant radial F external background, the covariant inverse symbol of D satisfies the exact triangle formula; its first radial residual is
−D0^{-1} D_F D0^{-1} + ½ D0^{-1} ad(F_{αβ})(∂_α D0)(∂_β D0^{-1}).
The local D_F is bounded O(F), so its first term is O(F/k²), one soft power better than the second O(F/k³). The second leading term, after the 1/2 physical normalization cancels, is exactly the continuum S_F of §1. The leading one-gauge source vertex is constant; its own radial triangle derivative is zero at that order, and derivative of the actual O(k,p) remainder gives a better soft degree. Thus the local high-spin inverse response has the continuum homogeneous log-bearing symbol, including signs, independently of detailed P_M stencil, provided the moving-coarse separation is justified. This establishes the local spin symbol piece of the bridge, not the full inhomogeneous stationary source memory and sum over actual conditional masks. Uniform bounds *before L* for all generated graph and source terms, or an exact fixed-ratio local-potential telescope, remain necessary to turn the computed shell coefficient into the actual γ<2 bound.

## 7. Native local gauge homogeneous symbol and nonlinear-curvature common term
November Theorem8.1 gives local stationary K=d_1†H d_1, H(0)=I and analytic fixed local moments. Theorem9.1 classical action consists of actual gauge-covariant transported metric base plus cubic/quartic curvature arrays r3,r4 with fixed path-incidence bounds. In a simultaneous small ordinary momentum expansion, its degree-two leading is standard 1/2 |dA|² in the native Lie norm. The transported metric leading action is the covariant curvature square with H(0)=I. Differences of metric symbols are O(k) at least; their direct cubic jet or transport derivative has one extra soft power. The r3 term has at least three ordinary linear curvature factors at cubic order and cannot change the homogeneous cubic degree-one symbol; r4 contributes no cubic. Equivalently gauge invariance fixes the leading degree-one cubic vertex from the quadratic one: a difference with zero quadratic degree-two moment has contraction of each cubic gauge argument equal to O(all momenta³), and a homogeneous degree-one transverse cubic polynomial in independent p1,p2 must vanish (each independent transverse argument would require one derivative). This is a local ordinary-symbol statement, independent of a global affine background on a periodic torus.

At first radial constant F, the leading derivative of the local gauge Hessian is therefore the continuum Yang–Mills Hessian. The local gauge completion R_U R_U† supplies the covariant longitudinal term, yielding H_loc+R_U R_U† with leading −D_B² δ_{μν}−2 adF_{μν}. All local higher stencil/path curvature residuals gain a power of k relative to the leading F derivative, by the exact radial transport triangle rule (the ordinary cubic difference has degree≥2, differentiating in external gauge momentum spends one). The auxiliary massive regulator T_U tails affect the lower shell cutoff but not the homogeneous annulus coefficient; their local radial inverse bound is the earlier 944math §6 bound C|F|/(k²+μ²)². Away from principal k=0 and μ→0 the leading C_F is +2 adF_{μν}/k⁴ as in §1. The actual raw local plaquette/clover curvature has leading F(B+g a)=F_B+g D_B a+g²[a,a] with the same antihermitian Lie bracket; differences have higher ordinary derivative weights. Thus the common nonlinear curvature contribution −2 is also a native leading local symbol, not an arbitrary continuum substitution. This still leaves the actual complete conditional covariance comparison using the corrected centered completion, the spin external wave normalization in the same donor coordinates, and all marked high-memory/support terms.
