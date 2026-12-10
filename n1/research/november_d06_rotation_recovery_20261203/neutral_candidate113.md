# R113: actual scalar physical-band test with growing exact clock order; macroscopic dense-collar replacement

D06 Issue #300 / PR #303, original Wilson–Majorana only, human operator Renko6626, native Dot Astra. Input 253b357b89ff41b7df4a652c2d87f695728e4300; pinned acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. No Codex, no change of route, score or G. Strict inner negative subpole, all four AP, K_cal=1, compatible fixed guarded physical P=Na or joint calendar P~a^-1. This is an actual physical-band **collar scale improvement**, not a bound proving the band's mass o(a²) or its angular isotropy.

## 1. Original complete source and a differently normalized high-order filter

Use the R102 actual clock representation (actual_spectral_candidate.md, 6d0ecc46ed445c94072612d767c790e241b8150f, §§1,4), R100 complete source/contact (r100_full_mass_contact_candidate.md, 7971f3653004e595169240354d26f1ab34ecf507), original R78 positive comparison and all affine source jets (compressed_gibbs_heatbath.md, 69cec95f49d52927e6a12e564e7cd27e2de68d43). At each fixed transverse grid momentum p and native even real sine/cosine source, the true original scalar Hessian on Matsubara bins has the exact form
    H(u,p)=E(p)+d(p) 1_{u=0}+ int_{h>0} s/(s+z(u)) dσ_p(h),
where z(u)=2-2cos u, s=4sinh²(h/2), σ_p is the positive DC-normalized measure of the original thermal transfer (both arcs, centered per mass), E(p) the complete equal-time contact, d(p) the static term. The measure is NOT postulated for the compressed gauge law. Multiplicative logmass convention changes only the contact. No Ward tuned trajectory is used.

Let u*>0 be a native grid frequency with u*~a. At fixed P choose first Matsubara u*=2π/N, at joint P choose an integer bin comparable to a. Fix growing L=ceil(C_A β), where C_A is a finite constant to be chosen for any desired fixed physical error exponent A. Eventually L>=3 and L u*→0. Set z_*=z(u*), ζ_j=z(j u*)/z_*, 1≤j≤L. These nodes are positive and distinct, all used bins are nonzero, and ζ_j is uniformly comparable to j².

The crucial normalization differs from using the unscaled polynomial product at growing order:
    b_L(t)= t ∏_{j=1}^L ζ_j/(t+ζ_j),       t=s/z_*,
    c_j = ∏_{l=1}^L ζ_l / ∏_{l≠j}(ζ_l−ζ_j).
Exact partial fractions after division by t give b_L(t)=Σ_j c_j t/(t+ζ_j), and
    Σ_j c_j ζ_j^v=0       (0≤v≤L−2).
For the last identity use coefficient x^{L−1} of the Lagrange interpolation of x^v at the ζ_j, with the fixed common numerator ∏ζ_j and denominator sign (−1)^{L−1}; alternatively expand the rational identity at infinity. Therefore
    B_L(p):=Σ_j c_j H(j u*,p)=∫ b_L(s/z_*) dσ_p(h)≥0.          (1)
All true equal-time contact and all static terms vanish exactly, for every finite L on the actual grid. On any fixed physical gap band c a≤h≤C a, t∈[t_0,t_1]⊂(0,∞). Since Σ_j 1/ζ_j≤C uniformly in L, the lower bound
    b_L(t)≥t_0 exp(−t_1 Σ_j 1/ζ_j)≥c_{t_0,t_1}>0             (2)
holds independently of L and cutoff (log(1+x)≤x for x≥0). Thus this is an actual positive read of the entire genuine physical band, with a **uniform** lower bound as the cancellation order grows. The old fixed-product filter without the ∏ζ_j normalization would not give (2).

## 2. Actual coefficient and exact clock-kernel bounds

Put θ=u*/2. Write sinc(v)=sin(v)/v (with its continuous value at zero). We have exact ratios
    ζ_l/l² = sinc(lθ)²/sinc(θ)²,
    (ζ_l−ζ_j)/(l²−j²)= sinc((l+j)θ) sinc((l−j)θ)/sinc(θ)².
For |v|≤1, |log sinc(v)|≤C v²; hence by summing the numerator and denominator logs, uniformly in every 1≤j≤L, the actual absolute |c_j| differs multiplicatively from the ideal square-grid |c_j^0| by a factor in [exp(−C θ²L³), exp(C θ²L³)]. The ideal exact factorial value (factor l²−j²=(l−j)(l+j) and multiply) is
    c_j^0 = (−1)^{j−1} 2 j² (L!)² / [(L−j)!(L+j)!].
Since (L!)²≤(L−j)!(L+j)! by comparing respective j-factor products, and θ²L³=o(1), this gives |c_j|≤C j² and Σ|c_j|≤C L³. At the last node,
    |2^{L−1} c_L|≤C L³ 2^(−L),
because binom(2L,L)≥4^L/(2L+1) (the maximal binomial coefficient bounds their average). Also |c_{L−1}/c_L|≤C L by the adjacent ideal factorial ratio 2L (L−1)²/L² and the same uniform multiplicative control. These are polynomial clock coefficient budgets, not a generic exponentially large Vandermonde bound.

Let K_L(t)=Σ_j c_j cos(j u* t) on the native integer time displacement t. More generally for a real v let P_L(x)=Σ_j c_j T_j(x), so K_L(t)=P_L(cos(u*t)). The L−1 exact roots are
    x_k=cos(k u*)        (k=0,...,L−2),
since T_k(cos(j u*)) is a polynomial of degree k in ζ_j through cos(j u*)=1−z_* ζ_j/2 and the exact moments above vanish. These roots are distinct for large N. The exact degree L leading coefficient is α_L=2^{L−1}c_L, nonzero. Parity of T_L means coefficient x^{L−1} is 2^{L−2}c_{L−1}, and T_j with j≤L−2 cannot contribute. Thus exact factorization
    P_L(x)=α_L (x−λ_L) ∏_{k=0}^{L−2}(x−x_k),
    λ_L=−Σ_{k=0}^{L−2} x_k − c_{L−1}/(2c_L),   |λ_L|≤C L .     (3)
No assumption on the sign or location of λ_L is used. For any fixed 0<v0<π, eventually (L−2)u*≤v0; then if |u*t mod 2π|≤v0 (principal representative), x=cos(u*t) and all x_k lie in [cos v0,1]. Combining (3) and the coefficient budget,
    |K_L(t)| ≤ C_{v0} L⁴ q0^(L−1), q0=(1−cos v0)/2<1.          (4)
For every t the simpler bound |K_L(t)|≤C L³ holds. This is a true **exponentially accurate removal of an entire macroscopic clock interval**, retaining only a neighborhood of antipodal clocks in any period of this chosen grid frequency. It uses actual trigonometric nodes, not substituting j² into the Fourier weights (whose polynomial small error would not pay a physical price).

Since β=4log N on the stated calendar, L=ceil(C_A β) can make L⁴ q0^(L−1) smaller than any prescribed fixed inverse power of N, and hence any given fixed power of a. The order is chosen sufficiently large once per target power, not one fixed order asserted to give superpolynomial error simultaneously. The fixed physical band bound (2) and all lattice estimates remain valid for this growing L because a² L³→0.

### Fixed higher numerator order: retain arbitrary IR rejection as well

For any fixed integer r_f≥1 (independent of cutoff, but as large as a prescribed power requires), take L>r_f and instead set
    b_{L,r_f}(t)=t^{r_f}∏ ζ_j/(t+ζ_j),
    c_{j,r_f}=(-ζ_j)^{r_f−1} c_j .
The same partial fractions and expansion at infinity give moments 0≤v<L−r_f, exact positivity and uniform lower t_0^{r_f} exp(−C t_1) on [t_0,t_1]. The actual weight comparison now gives |c_{j,r_f}|≤C_r j^{2r_f}, Σ|c_{j,r_f}|≤C_r L^{2r_f+1}; and |α_{L,r_f}|=2^{L−1}|c_{L,r_f}|≤C_r L^{2r_f+1}2^(−L). The clock polynomial has at least the L−r_f distinct listed roots for k=0,...,L−r_f−1 (there may be additional roots); write it as α_{L,r_f} Q_{r_f}(x) times the monic product over these roots, with Q monic degree r_f.

The remaining quotient is uniformly polynomially bounded for |x|≤1. Here are the details avoiding any bound on the locations of its other roots. For 0≤ell≤r_f, ideal factorial coefficients give
    |c^0_{L−ell,r_f}/c^0_{L,r_f}|
        = ((L−ell)/L)^{2r_f} binom(2L,ell) ≤ (2L)^ell/ell!.
The actual ratio retains this bound up to a fixed constant by the same sinc estimates. The coefficient of x^{j−2v} in T_j, divided by its leading coefficient, is
    (−1)^v j (j−v−1)!/[4^v v!(j−2v)!]
for fixed 1≤v≤r_f and j≥2r_f+2, hence O_r(j^v), and odd descending coefficients vanish. This formula follows by the elementary Chebyshev coefficient recurrence (or the standard finite polynomial formula, verified by T_{j+1}=2xT_j−T_{j−1}). Thus the first r_f coefficients below the leading monomial of P_L/α are O_r(L^k), k≤r_f: a j=L−ell term contributes to degree L−k only if k=ell+2v and then costs O_r(L^{ell+v})≤O_r(L^k). The monic product over known roots has its corresponding descending coefficients of degree loss k bounded by binom(L−r_f,k)≤L^k, because every root has modulus ≤1. Triangular coefficient comparison in P_L/α = Q_{r_f} × product gives descending coefficients of Q bounded by O_r(L^k), k≤r_f, recursively (the coefficient of loss k in Q is the loss k total coefficient minus the sum of products of previous Q coefficients with product coefficients of complementary loss). Consequently |Q_{r_f}(x)|≤C_r L^{r_f} on [-1,1]. For |u*t mod 2π|≤v0 all known factors have modulus ≤2q0 just as before, so
    |K_{L,r_f}(t)|≤ C_{r,v0} L^{3r_f+1} q0^(L−r_f).            (4a)
Thus the growing-order collar argument below holds unchanged for any fixed numerator order. In particular the same positive physical band filter now has true two-sided selectivity: for any fixed 0<η<1,
* h≤a^{1+η} gives b_{L,r_f}(s/z_*)≤C_r a^{2r_f η};
* h≥a^{1−η} gives t≥c a^(−2η), b≤t^{r_f−L}(C L²)^L, bounded by exp(−c_η β²) for all such t since r_f<L and L~β, log(1/a)~β.

Multiply by the original bounded DC mass B_m of R102 (polyβ at selected common masses or per-mass average; at every fixed mass the established polynomial-in-N bound suffices with larger fixed r_f). Thus one can exclude both these tails from the **same** positive band measurement to any prescribed power by choosing r_f and C_A appropriately. This does not say the physical gap window itself has small weight, nor that any one filter equals the full signed angular test. For readability §3 uses r_f=1 notation; (4a) and the polynomial coefficient cost are the sole substitutions for general fixed r_f.

## 3. Actual macroscopic spatial-collar covariance and dense force representation

Keep the same positive compressed fine law μ=μ_r(dU) ∝ exp(−βE+F_r) dHaar, complete finite interaction/read radius R=O(β² logβ), q_x=∂_{m_x}F_r and f_x=q_x−Eμ q_x. R78 and R103 force_bandpass_candidate.md (a1930981d176c5032a8c145ecd745d970616cd2e, §§1–2) restore the full scalar Hessian as covariance of these first marks plus the actual direct loop, explicitly allowed fixed local contact, and uniform superpolynomial undivided source error. The direct loop is gated by the same original CT bound |L(h)|≤polyβ exp(−c d(h)/β); polynomial sup on bad fields and superpolynomial bad-set error already paid. Any actual prescribed source-local contact is finite or point-supported; none is dropped by assuming that all source dependence is a point contact.

Fix e.g. v0=π/2 and a small constant κ>0; take b=floor(κ/u*) with κ chosen so that b≤N/100 and u*(2b+C R)≤v0 on all sufficiently late cutoffs. Such κ independent of cutoff exists since u*N≥2π and aR→0. Then b~a^-1, and the radius in **physical units** ab is bounded away from zero, unlike the fixed b=a^-δ (0<δ<1) of R103. The b≤N/100 condition keeps the fixed-fraction boxes separated also on the fixed P torus; no b=o(N) is needed for the following per-anchor box argument.

For each anchor x resample all stored fine links with both endpoints in the periodic max-distance box of radius b around x, and let O_x be the exterior sigma-field. This contains all eight incident links and the full fine q_x, b_e, D_e read in its interior for b≫R. First set g_x=Eμ[f_x|O_x]. Finite-range positive conditional Gibbs density shows g_x depends on precisely an O(R)-thick exterior collar of this box: factors not meeting the resampled region cancel in its positive conditional numerator/denominator. For y with d∞(x,y)>2b+C R, g_y and f_y are measurable in O_x, and symmetrically. Twice using conditional projection gives exact equality
    Covμ(f_x,f_y)=Covμ(g_x,g_y)
at such pairs. At smaller distance their difference is polynomially bounded (all marks and conditional expectations have polynomial sup). The construction is covariant under translations and proper signed permutations, with any torus seam restored by its spin-frame sign; only the precise actual source read is used. The complete b_e, D_e are not replaced by independent fields.

The same assertion holds on P(dU,dV)=μ(dU)K(dV|U), where K is the **actual normalized** product 81-path first retained channel, and with g_x^V=E_P[f_x|O_x,V_all]. Every K factor includes its normalizer and has true fixed fine guard. Given O_x,V_all its conditional integral is only a function of the fine collar B_x and the V labels whose complete guard meets the resampled region I_x, including those crossing into B_x. For distant anchors these label/read sets lie in the full exterior-plus-V of the other anchor, hence the same exact two-sided covariance equality applies (R110 force_compensation_candidate.md, 05105404d8d6bc9e5ee9eeddc19d72eb70963be6, §§1–2). One may leave the dense V law in its original nonstationary coarse phase; average every covariance matrix over simultaneous fine translations and hypercubic symmetries, as in R110; this preserves the exact original stationary fine C and the support/size of the difference. No pointwise independence of posteriors at fixed V.

More specifically retain R110's complete actual force mark D_x (incident-edge sum of β j_e·X_e E+j_e²+k_e affine quartic) and T_x (same retained-normalizer score compensation). Let d_x=D_x−EμD_x and P_x conditional projection on O_x,V_all. Then R110's exact local Haar identity on every resampled incident edge gives
    2(4+m) g_x^V = −P_x d_x + P_x T_x + e_x,   ||e_x||₂=sp.
There is no bad conditional signed denominator: algebra is on the literal globally smooth μK, native true source compared before conditioning. T_x is centered conditional on all U and is supported in the fresh V labels touching these e; their guard meets I_x. For all distant y, P_y d_y, g_y^V and P_y T_y depend only on exterior-of-I_x fine and retained coordinates whose guard DOES NOT meet I_x. Integrating the interior V labels on I_x before the fine conditional integral eliminates P_x T_x exactly against every such far mark, as in R110. The same holds for the other orientation. Thus all t–d, d–t and t–t terms are genuinely supported on d∞≤2b+C R, not assumed small independently. The sp error is priced after summing and the finite polynomial bounds; there is no approximation to a deterministic effective action.

For any fixed transverse momentum p Fourier-pair these differences against K_L(t) in the clock (real paired even convention). A compact difference kernel supported on d∞≤2b+C R has on that support |t u*|≤v0 using the shortest signed clock displacement (the grid makes cos periodic). By (4),
    |B_L[C_f^hat−C_g^hat](p)|
      ≤ C (b+R)^4 polyβ L⁴ q0^(L−1) = O_A(a^A).               (5)
Identically for the dense predictor, each compensation term, and the change from fine-only to dense: no marginal conditional variances or common global projector assumed. For the actual direct loop split at |t|=2b+C R; the first part is suppressed by (4) using at most N⁴ polynomial price, the second by the gate's exp(−c b/β) times N⁴ polyβ L³. This remains O_A(a^A) on the fixed/joint polynomial calendars. Undivided rare and approximation errors absorb Σ|c_j|=polyβ and the entire V=N⁴ price. Static/equal-time source contact is annihilated exactly in (1); the raw local loop and all predictor-covariance differences have been explicitly paid. Consequently in the original true scalar physical spectral test,
    B_L[H](p)=B_L[Cov(g,g)^hat](p)+O_A(a^A)
             =B_L[Cov(g^V,g^V)^hat](p)+O_A(a^A)
             =[4(4+m)^2]^(-1) B_L[Cov(P_x d_x,P_y d_y)^hat](p)
                    +O_A(a^A),                                 (6)
where the fine-translation/point-group average for dense quantities is understood. Every equality is uniformly **pointwise in p** at the same admitted strict mass (also after common per-mass-centered averaging with the A_m factor kept inside the integral). The kernel coefficients c_j grow only polynomially, and the true positive band lower bound remains uniform. Compared to R103 fixed cancellation order and R110 polynomial near-window replacement, (6) pays all active anchors/retained score errors up to actual positive physical collar radius (the shell width remains O(R) fine units) in this growing-order *physical band test*. It is not a claim about replacing the entire arbitrary H3 angular test at this radius.

For fine-only g, R88 actual_point_to_set_entropy.md (1bb8327d30bf2bf15093d0ae8a1da4642cb2a4e4, §4 (5)) implies
    Varμ(g_x) ≤ C β² logβ / b + sp = O(a β² logβ)+sp             (7)
at the stated common selected mass or corresponding per-mass average, since O_x is contained in the exterior of a box of base-site radius b−1 (inclusive endpoint convention). No such small variance is inferred for g^V, whose interior retained data may preserve local energy. Equation (7) is improvement of radius and a-power on the **single-site projected mark** in the positive physical-band read; it is not the variance of a volume-normalized transverse Fourier mode. In particular coherent low momentum modes of the remaining projected covariance can still give a large B_L value. Even at this macroscopic b the original q/D nonlocal angular covariance is unpaid. No pressure/tuned mass/source hierarchy claim, and no conclusion that the band test B_L dominates the full H3 signed angular defect without additional estimates of other spectral pieces.

## 4. Exact finite checks

Neutral113.lean proves downstream finite factor-envelope, bounded interpolation mass product, weighted clock suppression and positivity arithmetic; it is not a formalization of original continuum dynamics or the conditional Gibbs geometry. verify_neutral113.py checks exact rational cosine-node partial fraction identity, all moments and root factorization (including the missing last root formula), exact ideal factorial values, uniform polynomial coefficient bounds on the rational fixtures, positive band test with contact and static rejection, and the exponential kernel envelope on an exact x-grid. These verify finite algebra, not the physical Gibbs dynamics or the required missing long-range covariance estimate.
