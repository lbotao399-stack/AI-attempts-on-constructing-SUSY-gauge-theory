# Actual local chiral coercivity below sharp curvature threshold and local low spectral density

Source-only. Uses actual sharp weak-potential lattice Sobolev and chiral kinetic source311008b3 (its prior38e770 peer accepted and arbitrary cutoff b77a5067), true admitted overlap kernel, actual fixed short lift; no proof of occurrence of this weak/action class on charged p_* sector. This gives a conditional actual local opposite-chirality spectral trace bound without a global physical gap. It does not by itself bound the local index partition over an entire weak collar.

## 1. Actual Dirichlet chiral coercivity

Let B_L be a short microscopic cube of radius L→∞, L/n→0 in original finite gauge periodic/AP torus side n, and B_{2L} its true buffered enlargement. Assume actual raw adjoint plaquette weak cap delta→0 on B_{2L}, bounded local fundamental Wilson action there, and for ONE given chirality σ the actual clover curvature norm throughout this buffered region satisfies
   ||F_cl^σ||_{2,B_{2L}} <= 2π−ε0
for some fixed ε0>0. No analogous bound on other chirality is asserted. This is a deterministic actual condition, not continuum approximation.

Take ANY chiral u supported B_L, extended by zero; normalize if nonzero. Original actual arbitrary-vector kinetic extension b77a gives G² ≤ |<u,S_cl u>| + errors involving P2G, P2², r_*G² plus d²+Gd+P2d, d=||D u||. The exact local version of311008 uses true weak cap on support and buffer, local R_Q0 exponential tail, P2²<=C delta (G²+n^-2)+exponential tail, since action bounded and lattice nonsharp Sobolev. For supported u, G²>=c L^-2||u||² by torus Sobolev + support volume (L/n→0), so n^-2||u||²=o(G²). Thus all pure curvature errors o(G²), not requiring any small d in this estimate. Sharp discrete potential inequality gives
 |<u,S_cl u>|<= (1/(2π)) ||F_cl^σ||_{2,B_{2L}} (1+o(1)) G²+o(G²).
Errors containing d are bounded by C(d²+Gd) since P2<=o(G). Absorb the fixed strict curvature margin ε0 and then Gd by Young, get
   G(u)² <= C_{ε0} ||D u||²                        (1)
uniform EVERY supported chiral u in that actual domain and all sufficiently late cutoff subject to the stated true cap/action. This uses exact lattice kinetic and sharp weighted potential, not assuming smooth eigenvector or kinetic low-mode spread.

Let H=D*D, Γ reducing, P_B site projector onto B_L. Consider actual Dirichlet restriction H_B=P_B H P_B on its finite domain, chiral σ. It is not an independently built overlap with open boundary. By (1), as finite quadratic forms H_B>=c_{ε0} Δ^D_{U,B}, where Δ^D_U is actual covariant nearest-neighbor graph Laplacian with zero extension. Its gradient includes bonds crossing box as actual zero boundary values; no gauge-frame boundary omission.

## 2. Uniform Dirichlet spectral count and inner trace

Actual lifted Dirichlet covariant Laplacian is 8I−A_U with A_U nearest-neighbor unitary transport adjacency restricted B_L. Exponential power series of e^{-t Δ^D_U}=e^-8t Σ t^k A_U^k/k! and true path triangle bound its each diagonal trace by fixed internal dimension times scalar killed-lattice diagonal heat kernel, ≤the infinite Z4 scalar diagonal (short lift, all retained paths remain in box and no AP sign magnitude changes). Fourier integral on infinite lattice gives ≤C(1+t)^-2: for t>=1 use 4Σsin²(p_i/2)>=c|p|² in [-π,π]^4 and Gaussian integral; for t<=1 use1. Sum B_L sites, use minmax from (1), so Tr exp(−t H_B) <= C |B_L| (1+t)^-2 (constants depend ε0). Hence for λ>0 actual count N_B(λ) <=C L⁴ λ² for λ<=1 by t=1/λ and for λ>=1 by total rank; there is Dirichlet gap >=c/L² from support lower. No global physical Weyl law.

Each normalized eigenvector v_ℓ of chiral H_B with eigenvalue λ_ℓ has G²<=C λ_ℓ by (1) and ||v_ℓ||_4²<=C λ_ℓ by ordinary torus Sobolev (n^-2 lower term absorbed via λ_ℓ>=c/L²). Thus for any inner box B_r, r<=L/4,
  ||P_{B_r} v_ℓ||²<=C r² λ_ℓ.
Choose real b in (0,1), integer k>3. The exact positive smooth low filter T_B(b)=b^{2k}(H_B+b²)^-k yields
 Tr(P_{B_r} T_B(b) P_{B_r}) <= C r² Σ_ℓ λ_ℓ (b²/(λ_ℓ+b²))^k
                           <= C r² L⁴ b^6 .                 (2)
The last follows from bin λ<=b² giving λ≤b² times N_B(b²), and dyadic bins 2^q b²<λ<=2^{q+1}b² with weight<=2^-qk, λ<=2^{q+1}b², count ≤C L⁴ (2^{q+1}b²)^2. Sum 2^{q(3−k)}. Same actual true chirality and no assumption on spectral simplicity.

## 3. Compare to original global low projector in the inner region

Original H has true uniform exponential native kernel (product of actual D kernels). Define block-diagonal proof H_hat=P_B H P_B+P_Bc H P_Bc, PSD, same uniform weighted row/col bound by deletion, preserves Γ. For any real distance weight φ Lipschitz α, the Hermitian part of e^φ(H+b²)e^-φ differs from H+b² by kernel (cosh(φ(x)−φ(y))−1)H(x,y), with operator norm <=C α² by true absolute exponential second moment. Same for H_hat. Set α=c b sufficiently small to retain real part >=b²/2; inverse weighted op norm <=2/b². This yields true off-diagonal global/Dirichlet inverse products at rate cb, not requiring unguarded physical spectral gap.

Cross difference ΔH=H−H_hat connects opposite sides of actual boundary; for Q inner B_{L/2} (in the same short lift) its operator norm on Q <=C e^-cL by actual H exponential Schur, globally bounded. For rightmost Dirichlet resolvent powers on P_{B_r}, output remains in B_L, and outside Q their operator norm <=C_k b^-2j e^-cb L by weighted gap. Telescope k inverse powers and use exact inverse difference R_H−R_hat=−R_H ΔH R_hat, with the right factors applied to P_{B_r}. Thus
 ||[(H+b²)^-k−(H_hat+b²)^-k] P_{B_r}||
       <= C_k b^(-2k−2) e^-cb L.
Multiply by b^{2k}, restrict trace to fixed finite actual inner rank <=C r⁴. Since H_hat on B is H_B, (2) gives actual global chiral spectral projector bound
 Tr(P_{B_r} P_σ E_{c<=b}(H) P_{B_r})
   <= 2^k Tr(P_{B_r} P_σ b^{2k}(H+b²)^-k P_{B_r})
   <= C_{k,ε0} [r² L⁴ b^6 + r⁴ b^-2 e^-cb L].             (3)
Here E_{c<=b} denotes original singular height <=b (H eigenvalue<=b²), includes exact zero; first positive comparison spectral calculus. Excluding zero only decreases local trace. No positive-mass covariance substitution or signed trace cancellation.

For L→∞, r<=L^η with fixed η<1, and b=L^-p with (2+η)/3<p<1, the RHS tends to zero (polynomial exponent2η+4−6p<0, exponential bL→∞). This is a concrete actual lattice local opposite-chirality near-zero density estimate IF that chirality's actual weak-core curvature is below its sharp threshold on a much larger surrounding domain. A strictly below-threshold core alone without such surrounding coercive domain is not this conclusion.

## 4. Remaining partition-index/source limitation

This may help if an actual charged index-four kernel is deeply localized inside a much larger genuine weak opposite-coercive domain; original opposite nonzero spectral trace in a tiny core is then suppressed deterministically. However the earlier local index partition J=nu+B_F uses a tested scalar F whose weak-collar transition and high elimination require radius L and massive filter length 1/mu (b≫mu≫1/L). The residual whole-height signed low trace is over the ENTIRE F support up to L; (3) is only small on r≪L. Even comparing the smooth signed low filter with flat outside the nonflat core excludes a layer of width >=1/mu, too large for r b≪1; no automatic localization of the residual opposite-chirality trace to a tiny core. Thus (3) cannot be substituted as B_F<4 on the stated weak collar conditions. Nor has actual p_* sector occurrence of below-threshold opposite curvature, weak cap on a larger domain, or strong localized relative index been proved. This is an exact actual conditional local spectral density supplier; no score.
