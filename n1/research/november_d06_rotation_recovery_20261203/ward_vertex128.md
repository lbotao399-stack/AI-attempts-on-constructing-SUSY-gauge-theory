# R128: exact original E14 weak-field Ward vertex and a nonzero quadratic gauge translation defect

D06 Issue #300 / evidence PR #303, original Wilson–Majorana only, human operator Renko6626, native Dot root mathematical author, no Codex. Parent 85fe1aad3cef516021f3c8bfdd5eda1a0b3ecc09; frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Same original Wilson links, charge form, complete AP spin sections and site vector V_nu of R127 ward127 (b2632951aa62365ef79267b0f9095ae3464ac8be), not the reverse mixed V. Inputs: actual E14 Wilson specialization covariant_translation_stress_dec09.md blob c0622959cf28b586e86b71bf18abdea4ca146998 at 20c81a7a584bd7bbb7f075150311114b44cb6b7f, (4),(19)–(23),(29)–(31), and original stage30 Wilson current_and_ward.md blob 05529a8a27a14f7d99d927dc5f1daac5a51e85f5 at 2dfa7aa14f60c34d65ca5c51d4eab31b473c1919, (1),(2),(4),(6),(7). These are **exact Taylor jets at identity links**, with all finite Fourier modes retained, not a uniform weak-field approximation of the fluctuating law.

**Result:** the actual first-order fermionic operator defect for one gauge mode k and actual AP gluino mode p has a particularly small internal-soft multiplier: it is the true linear curvature times
```
 c_nu(k) c_rho(k)^2 - cos(p_nu+k_nu/2).
```
All terms, orientations and original spin projectors occur. It vanishes quadratically if both internal momenta are soft, but does not give an external-spectral soft estimate at hard internal momenta. The actual gauge action's quadratic translation breaking at total external momentum zero is generally nonzero; its obstruction is exactly an extra bond-axis second difference in the clover displacement, rather than a missing sign or a continuum Bianchi assumption. The zero-external jet is an internal-three-derivative price relative to the quadratic gauge action. This identifies a concrete higher-derivative sector without claiming that the full bare Ward vector or its physical middle-band norm is controlled.

## 1. Native midpoint symbol of the actual clover displacement

For an original link angle perturbation U_(x,rho)(t)=exp(t A_rho^a(x) T_a), the one-color calculations extend linearly in the three adjoint colors; no commuting-field assumption is made in the *linear* term. At quadratic order of the pure gauge action tr(T_a T_b)=-delta_ab/2 makes the colors independent. Use normalized Fourier on periodic gauge link **midpoints**:
```
 A_rho(x)=N^-2 sum_k a_rho(k) exp[i k·(x+e_rho/2)],
 d_rho=2 sin(k_rho/2), c_rho=cos(k_rho/2), d²=sum d_rho².
```
Take a symmetric cover convention k and -k with the associated midpoint phases; at Nyquist one may use the equivalent lower-anchor character with the correct sign when changing representative. All claims below are invariant under that change. Use p on the true AP grid, p_rho=(2n_rho+1)pi/N on the all-AP box. No zero fermion momentum is selected. In the single-gauge-mode block formulas of §2, display the vertex with the common factor N^-2 from the normalized gauge Fourier expansion stripped off: an actual orthonormal spinor matrix element is N^-2 times the displayed vertex. The unnormalized explicit gauge wave in §3 instead carries its stated volume factor.

The oriented plaquette angle at its own center is
```
 f_nu,rho^(1)(k)=i(d_nu a_rho-d_rho a_nu).
```
Indeed the forward differences from the two endpoints are exp(ik_nu/2)-exp(-ik_nu/2) and its other-axis analogue. Since U_p-U_p^-1=2t f_p T_a+O(t²), the original four clovers (E14, original current (4)) give exactly c_nu c_rho times this symbol at their site center. The uniform actual E14 displacement averages the two rho bond endpoints, with the adjoint transport equal to identity in this first-order term (curvature itself vanishes at identity). At the bond center the additional factor is c_rho. Thus the actual infinitesimal gauge transformation of angles to order t has symbol
```
 (delta_old A)_rho^(1)(k)=i c_nu c_rho² (d_nu a_rho-d_rho a_nu).        (1)
```
For tracking its geometric origin only, define f_b(x) as the average of the two forward-oriented nu,rho plaquettes based at x and x-e_nu (with the correct transported base in the nonlinear law, not needed at order one). Its linear link-centered symbol is i c_nu(d_nu a_rho-d_rho a_nu). Directly averaging the actual four clovers at both endpoints gives
```
 delta_old A_rho^(1)(x) = [ f_b(x-e_rho)+2 f_b(x)+f_b(x+e_rho) ]/4.
```
Thus the additional term is precisely a rho-axis second central difference divided by four, equivalently c_rho²-1=-d_rho²/4. This is an algebraic diagnostic: the actual E14 source is NOT replaced by the two-plaquette mark.

## 2. Exact free-background linearization of the full bare fermionic defect

Let P_rho^±=(1±gamma_rho)/2 and D0(p)=m+sum_(rho)(1-cos p_rho)+i sum_(rho) gamma_rho sin p_rho. Write b_rho(p,k)=gamma_rho cos(p_rho+k_rho/2)-i sin(p_rho+k_rho/2). Denote the color operator ad(a_rho^a(k) T_a) by the same a_rho in the products below (it acts only on color, commuting with spin). The derivative of the actual forward shift is e^{i(p_rho+k_rho/2)} ad(a_rho), and of the actual reverse shift is -e^{-i(p_rho+k_rho/2)} ad(a_rho); on the AP cover these identities descend with the seam sign. So
```
 (D'_A)_(p+k,p)=sum_rho b_rho ad(a_rho),
 (nabla'_(nu,A))_(p+k,p)=cos(p_nu+k_nu/2) ad(a_nu).
```
Here primed denotes field Taylor derivative at identity. The free difference of D0 symbols at p+k,p is exactly i sum_rho d_rho b_rho. Likewise sin(p_nu+k_nu)-sin(p_nu)=d_nu cos(p_nu+k_nu/2). Compute the two first-order terms in the original noncommuting operator commutator:
```
 [nabla_nu^c,D_W]'_(p+k,p)
 = [nabla0_nu,D'_A]+[nabla'_(nu,A),D0]
 = i cos(p_nu+k_nu/2) sum_rho b_rho ad(d_nu a_rho-d_rho a_nu).
```
No fermion mass term occurs; spin and color commute as stated, not two different covariant shifts. Insert actual (1) into the differentiated link terms of D_W (E14 (29)). The precise coefficient R_nu=delta_1,nu D_W-[nabla_nu^c,D_W] in the original remaining fermion insertion is therefore
```
 R'_nu(p+k,p)
 = i sum_rho b_rho(p,k)
       [ c_nu c_rho²-cos(p_nu+k_nu/2) ]
       ad(d_nu a_rho-d_rho a_nu).                             (2)
```
This holds for every actual p,k including lattice-scale momenta, AP corners, color contractions, and any real/complex Fourier polarization after real linear extension. It uses the full D_W, not physical inverse or projection. The site-vector smeared Grassmann insertion is +lambda^T C {epsilon,R_nu} lambda/4 with exact sign. Multiplication by epsilon carries its own external momentum; it does NOT imply that both internal p,k are in the physical low band. The formula remains valid when placing that anticommutator at its two actual endpoints.

The scalar mismatch in (2) is identically
```
 c_nu ((1-cos p_nu)-d_rho²/4) + sin p_nu sin(k_nu/2).
```
Hence its absolute value is at most (p_nu²/2)+(d_rho²/4)+|p_nu k_nu|/2 for shortest real p_nu,k_nu (or use their circular sine distances), with numerical constants. Norm b_rho<=1 because spin matrix has eigenvalues +/-1. On the joint internal soft region |p|,|k|<=δ<=1 the true first-order operator block therefore costs O(δ²) times sum of bare plaquette-curl amplitudes. In particular if all nominated internal input modes are on a physical fine-momentum ball δ=O(a), the linear vertex has two extra powers of a relative to linear curvature. This is a **joint internal-mode statement**, not an estimate of the full gauge average or of the physical transfer eigenpair norm. At fixed k≠0 and hard p_nu the multiplier is in general O(1), so external-frequency smallness alone cannot replace the internal price.

A separate exact observation for the strict-subpole compact scalar representative: at identity links D0 is invertible on the finite all-AP spin grid for sufficiently fine strict-negative m (indeed each sine nonzero or a Wilson corner with no zero, m in (-1,0]; if all sine zero, none on the even AP grid). Its inverse is color scalar, and R0=0. Thus the first Taylor derivative of the actual local Wick trace of the original smeared fermionic V_nu equals a trace with a single ad(a) factor and vanishes (tr_ad=0). This is true for arbitrary epsilon, including nonconstant local profile, before Fourier selection. It identifies a quadratic starting order for that gauge-only Wick jet in the identity chart. No assertion about arbitrary background inverse, singular histories or the clipped compact field off this chart. Positive signed source matching/true contact restoration in R127 still required.

## 3. The actual pure-gauge quadratic defect at zero total external momentum

The exact gauge action S_W=2 sum_p(2-Tr U_p), normalized by g^-2 and tr(T_aT_b)=-delta_ab/2, has quadratic coefficient
```
 S2 = (1/2) sum_(x,mu<rho,a) (f_mu,rho^(1)(x))²
    = (1/2) sum_k a(k)^* K(k) a(k),
 K=d² I-d d^T.
```
Use one color for notation. For constant test epsilon=1 the sum of the original E14 gauge breaking (21) equals the actual gauge variation delta_1 S_W: the explicit site gauge-stress divergence sums to zero on the periodic gauge torus, and the remaining -sum F E is exactly the force pairing in the original action (current_and_ward (6),(7)). Haar global divergence also telescopes. Thus the actual global pure-gauge quadratic breaking coefficient (including g^-2) is g^-2 sum_x grad S2 · delta_old A^(1), no arbitrary stress redefinition.

Gauge invariance allows imposing d·a=0 on a single nonzero k, since adding the longitudinal pure gauge component leaves (1) unchanged and K kills it. Work on this transverse polarization. Then K a=d²a, the diagonal d_nu part of (1) contributes purely imaginary to a* K delta_old a, and the other part contains
```
 sum_rho c_rho² d_rho bar(a_rho)=-(1/4) sum_rho d_rho³ bar(a_rho)
```
by transversality. Taking the real part yields the exact contribution at each native k (both conjugate labels counted, with normalized Fourier):
```
 Re[a* K delta_old a]
  = (c_nu d²/4) Im[ bar(a_nu) sum_rho d_rho³ a_rho ].         (3)
```
Sign check: Re[-i c_nu d² a_nu sum c_rho² d_rho bar(a_rho)] = Re[+i c_nu d² a_nu sum d_rho³ bar(a_rho)/4] = (+c_nu d²/4) Im[bar(a_nu) sum d_rho³ a_rho]. Thus there is no sign ambiguity from conjugate modes. Formula (3) has genuine three additional **internal** powers of d relative to the quadratic transverse action: |Re[...]| ≤ C |d|³ a*K a, using ||d^3||₂<=|d|³ and Cauchy. This factor has no dependence on the *external* summed momentum (which is zero). It disappears for continuum sampled smooth modes to this order but cannot be replaced by an external W³ factor for arbitrary cutoff fields.

For the diagnostic bond-centered linear field f_b, replace c_rho² by 1 in (1); then delta_new a=i c_nu[d_nu a-d a_nu], and Re a* K delta_new a=0 exactly for every a by Kd=0 and selfadjoint K. This explains the nonzero term in (3) as the extra literal E14 endpoint/clover averaging. It is NOT a prescription to change the actual source or proof of a nonlinear exact translation invariance.

**Explicit actual finite nonzero quadratic example.** On a periodic N=4 gauge torus let nu=0 and k=(pi/2,pi/2,pi,0), take midpoint color amplitudes (unnormalized paired modes)
```
 a=(sqrt(2), -sqrt(2)+i sqrt(2), -i, 0),
 d=(sqrt(2),sqrt(2),2,0).
```
Then d·a=0, and lower-anchor amplitudes a_rho exp(i k_rho/2)=(1+i,-2,1,0). The actual real link-angle array is twice the real part of these coefficients times exp(i k·x), with integer entries. Im[bar a_0 sum d_rho³ a_rho]=-4 sqrt(2), c_0=sqrt(2)/2, d²=8. Formula (3) gives -8 per Fourier amplitude product and -16 per site for the conjugate pair. Equivalently the exact coefficient of t² in delta_1 S_W for this one-color actual field is -16 N^4, times g^-2 for the original gauge variation. This is checked below directly by forming every original plaquette angle, every original four-clover and both endpoint tangents, and differentiating S2. Small t real gives a genuine analytic SU(2) path exp(t A T_3), arbitrary compact field, not a synthetic covariance. The example only excludes the statement 'this separate original gauge breaking is a periodic divergence even at quadratic order'. The full Majorana breaking, Jacobian and normalized spectral weights have NOT been identified with this classical jet, no physical lower bound, continuum nonvanishing, G obstruction or route change. A gauge Ward/Berezin contact can still cancel terms in separated physical tests.

## 4. Verification and next supplier

Strict Lean covers the finite transverse quadratic identity and the real mismatch/internal-soft price algebra; exact Python checks actual four-clover/endpoint action derivative and Fourier matrix vertex on original periodic/AP geometry, with exact modular cyclotomic and rational tests, no physical simulation. The actual analytic formulas are derived in §§1–3, not claimed as full formalization or a uniform weak-field estimate. Independently review source convention and signs. Still unpaid: high internal momentum contributions, nonlinear and noncommuting curvature terms in the **actual normalized** site-vector mid-band norm of R127 ward127. No D06 closure. Next use (2),(3) to test whether high-internal Ward pieces can be removed by actual score/contact or spatially local source projection (no assumption of small gauge potentials or continuum Ward invariance).

## 5. Stronger exact all-field decomposition: actual covariant differences and quadratic curvature remainder

The preceding linear diagnostic has a genuine nonperturbative analogue at the level of the original fermionic E14 operator. The gauge field is now arbitrary compact SU(2), with full noncommuting transports and actual periodic gauge / AP spin distinction. Fix distinct directions nu,rho. View T_rho as the original AP spinor shift, but write T_rho^g on adjoint curvature fields for the same oriented transport with **periodic** continuation. Write P_+(x) for the elementary loop (+nu,+rho,-nu,-rho) at x and P_-(x) for (-nu,+rho,+nu,-rho). Define
```
 F^+(x)=(P_+ - P_+^-1)/2,
 F^-(x)=(P_-^-1 - P_-)/2,
 A=(F^++F^-)/2, B=(F^+-F^-)/2.
```
The sign of F^- is fixed by the actual clover orientation. Exact base change gives F^-=T_nu^{g,*}F^+; verify that transporting P_+(x-nu) to x by U_(x-nu,nu)^-1 cyclically cancels its first bond, leaving (+rho,-nu,-rho,+nu), the inverse of P_-. Hence B=(1-T_nu^{g,*})F^+/2 is a genuine first covariant difference of one plaquette. Here multiplication by A,B means adjoint infinitesimal action at the output vertex where specified below.

Now the actual four-clover from current_and_ward (4) has two leaves incident to the positive rho bond, precisely these F^+,F^-, and its other two are the same pair at x-rho based back at x through the backward rho bond. The latter equality is verified by canceling the cyclically matching terminal or initial rho factor: P_+ at x-rho becomes (-rho,+nu,+rho,-nu), P_-^-1 becomes (-nu,-rho,+nu,+rho). These are exactly the missing two original clover paths. Therefore **without expanding a link**,
```
 F_nu,rho=(A+T_rho^{g,*}A)/2,
 barF=(F+T_rho^g F)/2
     =(2A+T_rho^g A+T_rho^{g,*}A)/4,
 barF-A=(T_rho^g+T_rho^{g,*}-2)A/4.                         (4)
```
This is the original uniform displacement tangent on the directed rho bond, not an alternative field.

There is an exact SU(2)-specific remainder in adjoint plaquette transport. For any P in SU(2), write f_p=(P−P^-1)/2. Cayley–Hamilton P+P^-1=(Tr P)I gives [P,X]=[f_p,X] on the fundamental Lie algebra. Consequently
```
 (Ad P−I)X = ad(f_p)X + E_p X,
 E_p X=[f_p,X](P^-1−I),
 ||E_p|| ≤ C ||1−P||² = C' I_p,  I_p=1−Tr(P)/2.              (5)
```
The last equality is a norm price: in the defining SU(2) operator norm ||1−P||²=2 I_p. Use ||f_p||<=||1−P|| and the commutator norm bound. The apparently non-Lie product is exactly the difference of two Lie-valued terms, so it has the required real adjoint matrix. This identity is valid on all compact links, including negative fundamental traces.

Direct path multiplication, keeping the AP signs of *both* paths to the same spin endpoint, gives
```
 [T_nu,T_rho]=(Ad P_+−I) T_rho T_nu,
 [T_nu^*,T_rho]=(Ad P_-−I) T_rho T_nu^*.
```
Use (5) with f_(P_+)=F^+, f_(P_-)=-F^- in the actual central commutator. Put C_nu=(T_nu+T_nu^*)/2, W_nu=1−C_nu, nabla_nu=(T_nu−T_nu^*)/2. Then exactly
```
 [nabla_nu,T_rho]
   = ad(A) T_rho C_nu + ad(B) T_rho nabla_nu + E_nu,rho,
 E_nu,rho = [E_(P_+) T_rho T_nu − E_(P_-) T_rho T_nu^*]/2.
```
Actual derivative delta_1 T_rho=ad(barF)T_rho, with barF fixed by (4). The forward defect is
```
 R_rho^+ := delta_1 T_rho − [nabla_nu,T_rho]
  = ad((T_rho^g+T_rho^{g,*}−2)A/4) T_rho
      + ad(A) T_rho W_nu
      − ad(B) T_rho nabla_nu
      − E_nu,rho.                                           (6)
```
The order of all operators is essential: neither W_nu nor nabla_nu is commuted past the rho transport or the coefficient. For rho=nu the derivative and commutator are zero. On the reverse hop, since delta_1 and [nabla_nu,·] are derivations and T_rho^-1=T_rho^*, their common difference on the inverse is exactly
```
 R_rho^- = − T_rho^* R_rho^+ T_rho^*.
```
Thus the full bare Wilson operator R_nu of (2) is -sum_rho [P_rho^- R_rho^+ + P_rho^+ R_rho^-] with the actual spin/color action; all mass and scalar diagonal contributions cancel identically. Equations (4)–(6) separate exactly a genuine second covariant rho difference of bond curvature, a curvature times genuine Wilson Laplacian W_nu, a first covariant nu difference times central derivative, and a quadratic fundamental plaquette remainder. They specialize at first order to (2); they neither discard paths nor claim commuting plaquettes. In the bare E14 Grassmann site insertion keep the actual anticommutator with epsilon.

**A bounded actual local coefficient/mark class, not a physical spectral closure.** Use R107 lift_mgf_candidate.md e7c6b042fa24ed4d3bd7d59c7adb75302418b9c4 and independent lift_mgf_review on the original H_sigma undivided-comass envelope, which has ∫exp(eta beta I_p)dH_sigma<=C for every true fixed plaquette and original strict subpole. Fixed moments imply ∫I_p^j dH_sigma<=C_j beta^-j uniformly, with no factor N and both real signed source restoration and rare exceptional fields already in H_sigma. Each E term in (6), after the full forward and **actual inverse-hop** restoration, has fixed coefficient range and fixed number of read plaquettes. Its coefficient absolute sum in a local degree-two Grassmann mark is ≤C times a sum of these actual I_p (norm-preserving real transports and seam signs, bounded spin factors, finite support). We may project each complete term to the actual source's charge self, real compatibility and appropriate geometric vector parity if needed: these are fixed real-linear operations commuting with the full exact sum; reflected/adjoint coefficient norms retain the same bound by a fixed enlargement of the roster. This does not claim that an individual forward term is a compatible source by itself.

With the original R107 factor (beta/c_0)^j for a degree-2j literal Grassmann monomial coefficient in H_sigma, a single such quadratic-curvature remainder mark has normalized absolute expectation O(1), and the connected true reading of two such marks at any positions (overlaps included, both literal Grassmann products) is O(1). Indeed their fixed coefficient roster is bounded by C Σ I_p, product by C Σ I_p I_q; Cauchy–Schwarz with the two fixed second moments gives O(beta^-2) even when p=q and across arbitrary displacement. The fixed Grassmann degree costs beta or beta², respectively, which cancels these coefficient prices. This is a uniform fixed-local **two-mark** absolute size bound on an actual original part of the bare operator, not a per-momentum covariance or summation over h. The other three terms still have linear curvature factors and actual fine derivative costs on rough fields; no N-smallness follows from (6) alone. The residual actual physical norm of R127 must use new decay, derivative price or a genuine physical score/spectral estimate. The pure gauge quadratic counterexample in §3 remains only a method limitation, not a physical obstruction or new G.

The separate exact noncommuting SU(2) tests below verify all four literal clover leaves under base change, both AP ordered commutators and forward/inverse defect identity on an actual rational link family, plus the exact quaternion remainder and bound. Lean finite ring algebra is supplementary; the true joint measure and all-field operator proof above receive separate analytical source review.
