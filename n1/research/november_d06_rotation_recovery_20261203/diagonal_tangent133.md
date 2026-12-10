# R133: actual source-matched temporal-diagonal transfer tangent (including the original gauge, Haar, and Majorana terms)

Issue #300 / evidence PR #303, D06 original Wilson–Majorana only. Human operator Renko6626, native OpenAI Dot Astra author lane r133_diagonal_dynamics; separate independent AI scope review requested. Input 112efd987a177ce4c8894ae972634badb2950369, frozen criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. Original all-AP positive physical finite transfer with signed normalization, same strict inner subpole beta=4 log N, real per-mass centered sources, even cofinal N. No Codex. This is an exact **complete original source identification**, not a proof that its logarithmic tangent is small, a Hamiltonian density, or the time-spacing derivative of a Wilson regulator.

## 1. Actual source and intrinsic center

Use original Wilson E14 covariant_translation_stress_dec09.md c0622959cf28b586e86b71bf18abdea4ca146998 at 20c81a7a584bd7bbb7f075150311114b44cb6b7f (8),(19),(29),(30); native all_slab_majorana_transfer.md e43f6139774cd87ca54f764fa8f9705667c8726c (4),(9),(11),(13),(14), source_transfer_theorem.md 75324f1cb1179284b54652d2eb2dc8f16e2087a5 (8),(18)–(24); R111 native_stress_candidate111.md 4bdf72ddcc85b10cab6873270fa63bec573754a5 and spectral_stress_candidate.md 9860c490d9bef8ee1f227e0c0df65e2b463c5a9b; R114 electric_clover_candidate114.md b225da5a1794616ac3e306167d042ed2cbebcaf9 (1),(2); R115 electric_candidate115.md 7fdc2384262321fa4505acdc919eee24a08baf0c and trace_dtn_row115.md 0e5afed52383c7bb131400646c97d3fc6a538cfc; R116 fermion_stress116.md 9e596893d82c9b2b042393efe0a6ad689a0c2fde (1),(4),(10), R117 flip117.md 2f262908c32852321d5754cd941755124641bc73 §§1–3 and gauge_complete117.md 2a6604dd1f7e613df28337978b9809bd6a825990 §§1–3, exact native source contacts and hard trace. R127 ward127.md b2632951aa62365ef79267b0f9095ae3464ac8be, actual common intrinsic reference measure and (1),(2),(6); R132 ward_fermion_eom132.md 829eaf3e9dd3629da6cfef3c6ae469119d49ba9a returns to this exact original temporal diagonal. All read and matched at their exact inputs; no adjoint-overlap formula is substituted.

Let K be the native product spatial-link electric Wilson convolution in local temporal gauge, k=K^(1/2), C=v F_kappa the complete held spatial site weight, X=k C k the actual positive selfadjoint transfer on the neutral physical Gauss/Fock space. One original AP seam (including transverse signed adjoint hops) remains in the exact ordinary physical trace. If the convolution was divided by its spin-zero coefficient, keep that scalar fixed at the base beta throughout a variation below; this avoids any vacuum normalization shift. Equivalently use unnormalized K, preserving all positive spectral ratios. Write X psi_i=lambda_i psi_i (positive eigenvalues, complete physical basis). The original intrinsic middle-band convention is the open-slab form with external lambda powers canceled (R127): a site mark between half electric factors S=k C_mark k gives site-centered intrinsic entries S_ji/sqrt(lambda_i lambda_j). A mark on a cut from central convolution multiplier b gives midpoint entries b_ji. Between site t and cut t+1/2 or cut t−1/2 the intrinsic translation factor is e^(±h/2), where h=log(lambda_i/lambda_j); a fixed symmetric half-cell average gives c_h=cosh(h/2). This follows by moving the outer powers in the two actual eigenvectors, without any fractional spatial translation. It is valid after common finite pads, division only by positive finite eigenvalues, and subtraction of a deterministic (diagonal-only) scalar. All displayed entries are matrix elements on positive support, NOT pointwise equality of marked path integrands.

Use any fixed real transverse profile f_x, in particular precisely H_tau* applied to the original real normalized sine/cosine profile from R111/R127 (H_tau is the spatial average). Define

    P_i^a(x)=D^L_(x,i),a + D^R_(x−i,i),a,
    Q_f=Σ_x f_x Σ_i,a (P_i^a(x))².
    M_f=−(beta/8) Σ_x f_x Σ_(i<j spatial),a |F_ij^a(x)|².
    J_f=(Σ_x f_x Σ_i,a (P_i^a(x))² C)_mult.
    Phi_f(C)=Σ_x f_x Σ_(b=c_k,c_k† at x) b C b†.
    C1_f=M_f C−J_f/(8 beta)−Phi_f(C)/(2r),       r=2κ.
    barf_(x,i)=(f_x+f_(x+i))/2,
    b_f=Σ_(spatial edges e) barf_e b_e,
    b_e=(∂_beta K_e) K_e^−1 on its PW basis (normalization scalar fixed).

D^L,R use the real Haar-skew generator convention of R114; their matched color contractions are formed on full gauge/Fock before Gauss projection. J_f means differentiation of C ONLY and then multiplication on the Hilbert wavefunction, not Q_f acting on the wavefunction. The scalar magnetic clover M_f is the original complete spatial clover, not Wilson plaquette energy. K commutes with Q_f and b_f because it is central one-link convolution; both can be unbounded but are fixed-order on spin blocks at fixed volume. b_e is derivative of the actual Wilson eigenvalue (R115), so the marked kernel t_e K_e equals b_e K_e, t_e=Tr_f(hg^−1)/2. All formulas are in the physical normalization of the actual E14 action.

## 2. Recover the original full diagonal, not a postulated anisotropy source

Original E14 site gauge T_tau,tau^g,site = (beta/8)(Σ_i |F_tau,i|²−Σ_(i<j) |F_ij|²). The actual positive time average T^g = A_tau^+ T^g,site includes adjacent slices. Apply R114 (2) to the full electric square including both past/future opposite-cut products; the factor 1/2 from the diagonal yields the marked site operator

    S_e = (2(Q_f X+X Q_f)−k J_f k)/(8 beta).

The repeated-face term of R114 (1),(2) is a separate literal trace. At each of the two cuts around site t, the spatial sum of the outgoing and incoming weights gives exactly (3/16) b_f after the factor 1/2 in the diagonal. Indeed R114 per square repeated coefficient is 3/16, and each edge occurs with weight f_x+f_(x+i) =2 barf_e. Average these site marks at t and t+1, including their genuine repeated-cut traces: the latter are (3/32)(b_f(t−1)+2b_f(t)+b_f(t+1)), centered at the cut t between the two sites. Their actual intrinsic coefficient is (3/8)c_h² b_f. The Haar (8) at that cut is −(3/4)b_f; the factor follows from Tr_f P=2t_e and f_x+f_y=2barf_e. This is the same Haar source, not an arbitrary scalar shift.

The magnetic site operator is k M_f C k. The actual ττ fermion curvature term vanishes identically since F_tau,tau=0. R116 (1),(4),(10) and R117 flip117 §1 replace the full temporal kinetic source, with exact disjoint EOM contact and deterministic term removed, by −(4r)^−1 (F_x(t)+F_x(t+1)). The native complete same-site flip map is C[F_x]=Phi_x(C), not a number-operator insertion. Thus its site coefficient before the time average is −Phi_f(C)/(2r). The relative chronological/source identities in R117 are essential: the literal source square at overlapping supports is NOT the square of an individually mapped insertion. The identification on positive support follows using the genuine disjoint padded source/EOM tests; original source derivatives at collisions remain the native R116/R117 exact contact, not replaced by a proposed deformation Hessian.

Combining the charged, gauge, and Haar terms, with every actual spatial normalization inside f, the complete centered strict intrinsic diagonal entry A_f (R127's A, before squaring) is exactly

    A_f,ji = c_h² Q_f,ji/(2 beta)
             + c_h (k C1_f k)_ji/sqrt(lambda_i lambda_j)
             +(3 c_h²/8−3/4) b_f,ji .                       (1)

A_j,i here denotes the actual operator entry; R127 D_A subsequently uses its absolute square and positive folded thermal weight, not a Fourier covariance substituted on a signed measure. The Q coefficient comes from (lambda_i+lambda_j)/sqrt(lambda_i lambda_j)=2c_h, followed by the actual time average. The formula works for arbitrary f, including the actual soft spatial harmonics, not just spatially uniform f. Ties also have c_h=1 but do not enter the strict derivative budget.

## 3. A source-matched positive one-sided transfer tangent

For fixed f≥0, use the following actual operator deformation, only as a way to differentiate the source at zero (not a claimed physical anisotropic regulator):

    K_s = exp(s Q_f/(2 beta)) ⊗_e K_(beta−(3/8)s barf_e),
    k_s = K_s^(1/2);  C_s=C+s C1_f;  X_s=k_s C_s k_s,     s≥0 small.    (2)

Tensor product here means the product of central one-link convolutions, acting trivially on Fock. The heat factor in (2) acts on the complete link space and commutes that product; use the fixed normalization of §1. Q_f preserves each finite Peter–Weyl spin roster, selfadjoint nonpositive on each such block since each P is skew and f≥0. The orthogonal sum gives a nonpositive selfadjoint operator and contraction semigroup for s≥0. This is one-sided; arbitrary negative heat time is not permitted for Wilson's actual factorial spin tail. Every perturbed beta_e is positive for sufficiently small s; all plaquette convolution coefficients remain positive central. At fixed finite spacetime lattice (only spatial gauge variables in C), F_kappa>0 smoothly on the compact link space; its minimum eigenvalue is strictly positive at fixed volume, NOT bounded uniformly in volume. C1_f is smooth bounded selfadjoint there; hence C_s>0 for sufficiently small s at that cutoff. All factors commute exact Gauss and parity. K_s retains injectivity; X_s positive. Thin/signed profiles f are defined by differences of the two positive-profile tangents f_+,f_-; no invalid indefinite heat exponential or common positive negative-time parameter is invoked.

The true Wilson character tail at each fixed volume is factorial in spin; K_s^(1/2) and its fixed-order one-link derivatives converge in trace norm, uniformly in a small beta_e interval. More explicitly, the positive power series of I_n(beta_e) is bounded by a constant times (beta_max/2)^n/n!, and I_n'/I_n=n/beta_e+I_(n+1)/I_n≤n/beta_min+1 (actual positive ratio from the tilted integral, R115 electric_candidate115 §1); the extra −1/beta_e from the Wilson scalar and fixed spin-zero normalization is harmless. This bounds the derivative of the square-root coefficient by its factorial half-tail times a polynomial spin factor. The spin dimension factors and fixed polynomial generators of Q_f also cost only polynomial powers. For e^(sQ_f/(2beta)) at s↓0 on each finite block, difference quotient bounded by |Q_f|/(2beta), so dominated sum establishes the one-sided trace-norm tangent. Consequently

    Xdot_f = (Q_f X+X Q_f)/(4 beta)
             −(3/16)(b_f X+X b_f)+k C1_f k,               (3)

with trace-norm derivative at fixed cutoff only. (3) is linear in f and works for the signed-profile difference. No uniform differentiability, inverse electric kernel, or full operator log-domain differentiability is assumed.

For each positive eigenpair define the **spectral-cut logarithmic tangent**

    L_f,ji = ((log lambda_i−log lambda_j)/(lambda_i−lambda_j)) Xdot_f,ji

with diagonal divided difference 1/lambda_i. For uncentered/EOM-adjusted entries the continuous factor below also applies at ties; any difference from ordinary thermal or deterministic centering is a scalar on the diagonal and annihilated by the strict derivative norm. This is literally the derivative of log(P X_s P) on ANY fixed finite original spectral subspace P containing the two eigenvectors, since the positive matrix at s=0 is differentiable there. The divided difference follows by differentiating the resolvent integral for the finite positive matrix, integral_0^infty du/[(lambda_i+u)(lambda_j+u)]. It is independent of that finite compression. We only use the stabilized entries, not a strong derivative of log X_s on the whole Hilbert space or existence of a local logarithmic Hamiltonian. Thus

    Xdot_f,ji/sqrt(lambda_i lambda_j)= (2 sinh(h/2)/h) L_f,ji.  (4)

Combining (1),(3),(4) gives the exact source-specific equality

    A_f,ji = (sinh h/h) L_f,ji
                + (3/4) sinh²(h/2) b_f,ji .                 (5)

No chronological pair ordering or noncommuting C factor was exchanged in obtaining (5). Ties use the continuous multiplier sinh(h)/h=1.

## 4. Physical residual: paid trace, exact remaining genuine logarithmic tangent

Use R127's common positive intrinsic DC pair measure for each actual f (paired real cos/sin), spatial lattice counting normalized by V_s^-1, soft region W>=c/N; common recentering and every source weight as above. Let K_W(h) be the exact positive hard-interpolation kernel of R127 (2), comparable to W²/(W²+h²) on 0<h≤H0, fixed H0. Write dD_L for the same positive thermal weight applied to |L_f,ji|² (no transfer substitution). The R115/R117 true literal trace hard estimates plus R127 hard-node positive pivot applied to this original even midpoint source imply

    ∫_(soft)∫_(0<h≤H0) h² dD_b ≤ poly(beta) W³.

Indeed b_f is exactly a bounded finite transverse average of t_e cut marks in intrinsic matrix elements; unmodified cut-time trace covariance is positive away from its true collision, which is a fixed support polynomial on a native cut (b'_e not omitted). Each individual true trace hard W³ supplier controls its own positive pivot. No uniform all-energy intrinsic bound is needed. The exact trace residual of (5) in the R127 norm of sinh h A has squared integral at most

    C_H0 ∫ K_W(h) h^6 dD_b
         ≤ C_H0 W² ∫ h² dD_b
         ≤ poly(beta) W^5,                                (6)

since h^4 K_W≤C_H0 W² for h≤H0. At h~W the same argument yields W^7, though not needed here. Ties vanish under the derivative exactly. Thus triangle in the same intrinsic measure (including actual row weights) gives

    | ||sinh h A||_(K_W) − ||(sinh² h/h) L||_(K_W) |
          ≤ C sqrt(poly(beta) W^5),     0<h≤H0 .          (7)

The same bound holds on any subband, in particular the precise active R127 middle interval. Since sinh² h/h is comparable to h on this bounded interval, the true remaining diagonal debt is equivalently

    ∫_(soft)∫_(R127 active h interval) K_W(h) h² dD_L
                                  ≤ poly(beta) W² B0,

where B0=W³+W N^−γ is the actual R130 reverse_gate130.md bb4e1890ae2722e526f450ccc87bf512fe5fa3f3 reverse mixed budget, γ=.001695952274766236. Error W^5≤W² B0 is already paid; the omitted h>H0 and interpolation contacts are independently paid R127 terms. This tightens the statement from an unspecified anisotropy tangent to an exact actual source-matched tangent with no extra source power to recover. It does NOT prove that estimate, infer a Hamiltonian-density decomposition, assert that L_f commutes with X at p=0, or equate the diagonal with the ordinary derivative of the Wilson couplings. The source hierarchy, physical tuned mass, outer volume and D10/Spin(4) remain open. A nonuniform thermal spectral-smallness estimate for these actual logarithmic tangent entries, not a static spin/momentum restriction or another contact Ward identity, is now the source-specific target.

The distinct companion diagonal_hopping133.md gives an actual native p=0 nonconservation result for *isolated temporal fermionic pieces* to prevent an incorrect route shortcut. That statement is not a lower bound on the full original diagonal or a D06 counterexample. No new G, score, or owner change.
