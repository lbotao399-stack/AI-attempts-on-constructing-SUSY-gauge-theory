# Bare AP closed-Pfaffian half-period kernel: analytic finite-volume limit and periodic free denominator (Dec 27)

Research-only follow-up to np-closed-Pfaffian-spin2-running-subtracted-shape-dec27.md. Literal bare overlap, AP fermion, periodic centered Gaussian gauge with zero/toron mode removed, linear clovers, no gauge self-interaction or physical source matching. Independent proof below concerns same fixed shape d/N=1/2, not infinite-volume/diagonal coupling limit. No branch writes.

## 1. Exact reduced free denominator and its continuum limit

Plane order (12,13,14,23,24,34). Native f++ row a=(0,1,i,−i,1,0), reflected b=(0,1,i,i,−1,0). On temporal axis by proper spatial cubic symmetry v=a^T B0 b=2(B_B−B_E), with B_B/B_E diagonal magnetic/electric plane. For h_i=2sin(k_i/2), b_i=h_i², c_i=1−b_i/4=cos²(k_i/2), linear clover diagonal plane symbol c_i c_j(b_i+b_j)/Σ b. Spatial sum write A=b1+b2+b3 and x=h4². For A>0, time Fourier sum S0(A,d)=N^-1 Σ exp(ik4d)/(A+x), α=2asinh(√A/2):
S0=(exp(−αd)+exp(−α(N−d)))/(2sinhα·(1−exp(−Nα))).
This is exact periodic one-dimensional massive Green. The electric numerator c1(1−x/4)(b1+x) divided by A+x is a degree1 polynomial plus remainder c1(1+A/4)(b1−A)/(A+x). For d≥2,N−d≥2, polynomial time Fourier supported d=0,±1 and vanishes. Magnetic numerator independent time momentum. For spatial zero A=0, B_B=0, B_E=c4 on k4≠0; its zero-frequency missing term gives Fourier −1/N at d≥2. Therefore exactly
N⁴ v_N(d)=2+2N Σ_{k_sp≠0} [c1c2(b1+b2)+c1(A−b1)(1+A/4)] S0(A,d).
The additive +2 is the missing **periodic gauge zero mode**, not AP determinant or toron physics; retaining a divergent Gaussian zero mode not allowed. Full gauge toron contribution is not addressed by this bare computation.

At d=N/2, S0=1/[2sinhα sinh(Nα/2)]. For fixed l∈Z³\0 let x=2πl, q=|x|. Then A→q²/N², αN→q, numerator N²→A0=q²+x2². Bound αN≥c|l| on full spatial cube (sin t≥2t/π for t≤π/2 and asinh bounded below linearly), and numerator ≤C|l|²/N². The summands of N⁴v bounded C|l|exp(−c|l|), hence dominated convergence. By cubic averaging
v_*=2+Σ_{l≠0} A0/[q sinh(q/2)]
=2+(8π/3)Σ_{l≠0} |l|/sinh(π|l|).
Numerical v_*=12.70061065160191 (cubic truncation R20; tail exponentially small), G_*=6v_*²=967.8330655415036. Positive denominator bounded away from zero.

Expansion to next order: s4=Σ x_i⁴, a3=−(s4/q+q³)/24,
A2=−(x1⁴+2x2⁴+x3⁴)/12 + [(x2²+x3²)²−(x1²+x2²)²]/4.
Then α=q/N+a3/N³+..., N² numerator=A0+A2/N²+..., and
N⁴v_N=v_*+D/N²+O(N^-4),
D=Σ_{l≠0}[A2−A0((a3+q³/6)/q + (a3/2)coth(q/2))]/[q sinh(q/2)].
Uniform remainder proof: split |l|≤N^γ with sufficiently small fixed γ (e.g. 1/10) where Taylor denominators and exponent perturbations controlled, each omitted term bounded N^-4 times fixed polynomial in |l| exp(−c|l|); outer tail exponentially small. D=263.44113210719223, hence rescaled Gram N⁸G0=967.8330655415+40150.35898212807/N²+O(N^-4). Large coefficient explains finite lattice variation, not a bad normalization.

Reduced free exact results N14/16/18/20/24/32/40/48/64/80/96 rescaled Gram:
1236.87628231837,1158.87164784129,1111.55286676284,1080.51896545971,1043.10987009132,1008.71362420329,993.59657625567,985.57861570348,977.73526602400,974.14725702764,972.20923130175.
Exactly reproduces N4–12 earlier. No N14 fermion job.

## 2. Fixed Fourier modes of the subtracted polarization

Use dimensionless external gauge k=2πm/N, integer m≠0. A_f=1/(6π²). Let Π_N(k) be exact midpoint Pf Hessian from previous note, and Π_sub,N=Π_N+A_f logN·K(k), K=hatk² I−hatk hatk^T. The coefficient is canonical g^-2 action convention. Periodic gauge k=0 is excluded. Define D̃=ND, C̃=C/N², Π̃_N=N²Π_sub,N. For fixed m≠0, D̃→i(2πm) exterior derivative, C̃→P_T/(2π)²|m|².

For transverse unit a⊥m, take a_N projection onto hatk⊥ and normalize, l_N=hatk/|hatk|. Their limit a,l=m/|m|, errors O(N^-2) for fixed m. Exact Π_N l_N=0, and formal two-branch k=0 continuation transverse-minus-longitudinal summed over p vanishes by isotropy. So the earlier matched hard/soft representation generalizes to fixed m. Set k0=2π/N, p=k0 u, u∈(Z+1/2)^4. Define F_{a,l}(p,t m) exact Pf density direction a−l, both branches retained. Then j_{a,m}(p)=−2∂²_t F_{a,l}(p,tm)|_{t=0}. Soft j_s^{a,m}(u)=8{(1/2)Σ_{s=±1}[(u·a)((u+sm)·a)−(u·l)((u+sm)·l)]/[|u|²|u+sm|²]−[(u·a)²−(u·l)²]/|u|⁴}. Homogeneous tail j0^{a,m} is |m|² times the rotated formula in the finite-constant note. No AP u or u±m zero. Its sphere angular mean is (4/3)|m|² |u|^-4. Difference j_s−j0=O_m(|u|^-6), hard j−j0=O_m(|p|^-3), as prior proof. Thus with sphere hard/soft matched constants C_h,C_s and local log coefficient A_f|m|², 
−a^T Π_N(k) a/k0² − A_f |m|² logN → C_h+C_s−A_f |m|² log(2π).
Equivalently a^T Π̃_N a converges to −4π² times that constant. Polarization recovers transverse bilinear tensor; longitudinal vanishes. The tiny a_N,l_N variation is controlled by uniform estimates below and quadratic continuity. This construction retains actual AP continuum torus finite shape and does not assert universal hard finite constant independent of direction.

## 3. Uniform symbol bound and difference criterion / proof for point limit

Claim (subject to independent audit of the finite-difference step below): for finite torus smooth midpoint charts and m≠0, for every fixed derivative order r, 
||Δ_m^r Π̃_N(m)|| ≤ C_r (1+|m|)^{2-r}(1+log(2+|m|)),
using shortest representative |m|; appropriate sign conjugations when crossing Nyquist in midpoint gauge frame. Near m=0 choose any bounded extension; only finite shifts in small |m| require it, gauge zero itself omitted. Consequently B1_sub symbol D̃ C̃ Π̃_N C̃ D̃† has finite-difference bounds C_r (1+|m|)^−r(1+log(2+|m|)). These suffice for uniform high-mode tail of *point* kernel on separated grid, unlike fixed-mode convergence alone.

Proof skeleton with actual finite formulas:
(a) Gapped H, S1,S2 direct matrices analytic in p,k with uniform fixed k derivatives. D^-1(p)=−2i slash p/p²+O(1) near only physical zero, derivatives of remainder order ρ^{-r}; elsewhere smooth. S2 logtrace terms have only D^-1(p), k derivatives bounded times 1/|p|; both ± branches even; total difference from k=0 O(k²) and derivatives at r=1 O(k), higher bounded, uniformly AP sum. Bubble has pair D^-1(p),D^-1(p±k); continuum leading term over branches for direction a is −[2(p·a)((p+sk)·a)−|a|² p·(p+sk)]/[|p|²|p+sk|²], averaged over s. Gamma trace and cos factors as prior note. Higher powers gain one p-scale on far shell.

(b) For external magnitude κ=|k| and AP p-grid spacing k0, choose far/near smooth cutoffs fixed relative to a base external momentum k*. On finite-difference stencil |δk|≤r k0 with κ≥C_r k0, all k' within κ/8. Choose far |p|≥8κ and transition support; there p,p±k' away from zero uniformly. Near region |p|≤Cκ, isolate disjoint balls of radius cκ around p=0 and p±k*=0. On p-near ball p±k' distance≥cκ; derivative of smooth other propagator costs κ^-1 per order and 1/κ initial singularity, cutoff derivatives likewise. On q-near ball reindex q=p±k' exactly at each integer grid shift; this maps AP mesh bijectively, freezes q singularity. Cutoff p(q,k') and smooth p propagator can be differentiated on continuous k' neighborhood, retaining distance≥cκ. Outside these near balls both legs away≥cκ. Thus finite difference order r has summed near bound (in physical k units) C_r κ^{2-r}: AP sum of |p|^-1 over ball radius Cκ ≤Cκ³ (smallest AP |p|≥c k0 and shell #≤C V ρ⁴). Difference divided by k0^r is controlled via integral of continuous derivatives of these reindexed terms; no differentiation of a singular moving q on fractional mesh. For r=0 subtract k=0 integrand (bound κ²). Regime κ≥constant on Brillouin torus uses cutoffs of fixed radius and same argument, with uniform derivatives. For finitely many small m (|m|<C_r), use r=0 bound at all neighboring modes to bound finite differences; constants enlarge.

(c) Far region r≥3: differentiated bubble O(|p|^{-2-r}), radial sum O(κ^{2-r}); D2 terms smaller. For r≤2 expand each far factor through degree2 in k' about zero, fixed far cutoff means no derivative of varying annulus. Sym ± implies linear term zero. Constant vanishes in any positive-order difference; for r=0 use exact transverse−longitudinal subtract (unit vectors) giving total summed k=0 difference zero, rather than claim toron Hessian zero. Full leading continuum angular second-degree tensor is transverse: choose k along e4. For e1 direction, angular quadratic coefficient of logPf bubble is −1/3 × k²/p⁴: expansion averages 8/24−4/4−2/4+1+1/2=1/3 before overall minus. For e4 (longitudinal), average 8/8−4/4−2/4+1−1/2=0. Continuous rotation gives −A_f (k²I−k k^T) log(1/κ) after spin, angular measure and 4/V extraction. Higher lattice symbol gains one power, second derivative O(p^-3) sum bounded. Third Taylor remainder derivative order r≤2 bounded C κ^{3-r} p^-5, sum O(κ^{2-r}). Fixed annular AP sum of homogeneous −4 coefficient compared to integral with midpoint cell derivative O(k0 p^-5) gives O(k0/κ)≤C, multiplied by quadratic k'^2. Smooth cutoff transition contributes O(1) finite. Thus far leading log coefficient independent of local external finite-difference stencil; remaining degree2 coefficients bounded.

(d) Subtract +A_f logN K(k'). For r≤2 combine far log polynomial with exact hat kinetic: K(k')−(k'^2I−k'k'^T)=O(κ^4), derivatives O(κ^{4-r}), times log(1/κ) harmless. Leftover log(Nκ)=log(2π|m|) scales polynomially. For r≥3 derivative of added K logN term bounded C_r logN; after multiplying N² and k0^r this is O(N^{2-r}logN) ≤C |m|^{2-r}(1+log(2+|m|)), since (|m|/N)^{r-2}log(N/|m|) bounded. For r=0 use transverse projection (Π_N exact hatk-null) and compare equal-length a to longitudinal; a⊥hatk differs from k⊥ by O(κ²), harmless κ⁴ log(1/κ). Hence all orders as claimed. Midpoint k periodicity up to signs on vector components; product curvature symbol B1_sub is truly periodic, since D and C carry compensating phases. Near periodic boundary work on local lifted chart; small momentum excluded.

(e) Discrete product rule, with scaled D̃ symbol order1 and C̃ order−2 (derivatives cost each |m|^-1 off zero), yields B1_sub order0 log. For dyadic shell |m|∼R, smooth cutoff Δ^r costs R^-r, #m≤CR⁴. At d/N=1/2 time axis, repeated finite difference/summation by parts costs |1−exp(iπ)|^-r=2^-r. Shell amplitude ≤C R^{4-r}(1+logR). For r=6, sum tail R≥R0 ≤C R0^-2(1+logR0) uniformly N. Outer shell smooth periodic complement around m∼N; same bound. Then fixed-mode convergence of §2 implies actual N⁴ B1_sub,N(d e4) converges along d=N/2 even-N sequence, not just smoothed probes. This is canonical smooth dyadic Fourier evaluation of limiting torus distribution, not an assertion of absolutely summable sharp Fourier series. Similarly free B0 no log. More generally for separation fractions bounded away from coincidence one component gives bounded summation-by-parts denominator. Smooth supported local composite O profile can use uniform off-diagonal convergence to multiply these kernels and sum.

Conclusion if independent proof audit accepts (a)–(e): S_N(d)=A_N(d)+2A_f logN for point half-period converges to 2(a^T B1_* b)/v_*; therefore matched doubling residual →0. No explicit numerical value of B1_* yet. Without difference estimate, only smooth distribution criterion follows from uniform r=0 growth and fixed-mode convergence. All statements are exact bare Gaussian continuum finite-period response, not full interacting MOM, not infinite-volume, and not joint β-first toron measure. In particular omission of periodic gauge zero mode is integral to definition; AP fermion finite holonomy/spin effects remain in soft tensor. No gauge+ghost or nonlinear source terms.

## Reduced free reproduction

```python
import numpy as np,itertools,math
def vScaled(N,d):
 n=np.arange(-N//2,N//2,dtype=float);h2=4*np.sin(np.pi*n/N)**2;c=1-h2/4
 b1,b2,b3=np.meshgrid(h2,h2,h2,indexing='ij')
 a=b1+b2+b3;ok=a>0;alpha=2*np.arcsinh(np.sqrt(a[ok])/2)
 # stable Green: pair exponent /2sinh(alpha)/(1-exp(-N alpha))
 S=(np.exp(-alpha*d)+np.exp(-alpha*(N-d)))/(2*np.sinh(alpha)*(-np.expm1(-N*alpha)))
 c1=(1-b1/4);c2=(1-b2/4)
 Ab=c1*c2*(b1+b2)+c1*(a-b1)*(1+a/4)
 return 2+2*N*np.dot(Ab[ok],S)
def vinf(dfrac,R):
 x=np.arange(-R,R+1);a,b,c=np.meshgrid(x,x,x,indexing='ij');r2=a*a+b*b+c*c;r=np.sqrt(r2[r2>0]);a=a[r2>0];b=b[r2>0]
 S=(np.exp(-2*np.pi*r*dfrac)+np.exp(-2*np.pi*r*(1-dfrac)))/(-np.expm1(-2*np.pi*r))
 return 2+2*np.pi*np.sum((r*r+b*b)/r*S)
for N in [4,6,8,10,12,14,16,18,20,24,32,40,48,64,80,96]:
 v=vScaled(N,N//2)
 print(N,v,6*v*v,flush=True)
for R in [4,8,12,20]:print('continuum',R,vinf(.5,R),6*vinf(.5,R)**2)

```
