# R137 — Mesoscopic relative charged propagation down to vanishing physical time

Issue #300 / evidence PR #303, original Wilson–Majorana only, human operator Renko6626, native Dot root mathematical author; separate AI mathematical/source review required. Exact input 282e837a8cb7449436079424fc75413680a8ed20, frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. All original all-AP thermal states, physically normalized by original neutral Z; same strict inner subpole and admitted tilings as R136. No external charged normalization or different regulator. This extends the actual R136 quarter-circle propagated Gram, not the actual instantaneous Gram or coincident source contact.

## 1. Inputs and new distinct bound

At one of the two actual placements L=X or T, write L_n, L_c for its restrictions to physical Gauss and the fixed one-site adjoint isotypic sector at the relevant anchor. Read the actual `charged_gram136.md` blob e6219c249cee8ee7da9c8d82ed39b19a4d770c14 (4a), (5), (11), (12)–(15), and `physical_tangent135.md` 5ce06f93e14920da28523e5bf823a72d3ac6d4fa (18)–(20), `ward127.md` b2632951aa62365ef79267b0f9095ae3464ac8be (1),(2),(6). In R136 Eq. (11), O is one actual charged constituent (electric midpoint P, relative a_P*, magnetic clover component, full linear CAR flip). It acts on smooth full-space eigenvectors, and O* is its formal adjoint there. Smooth eigenvectors and actual local invariant Casimir moments justify the fixed products. The genuine physical and charged fourth moments satisfy

    M_n := Z^-1 sum_(i phys) lambda_i^N ||O*O zeta_i||^2 <= poly(beta)
    M_c := Z^-1 sum_(m adj) mu_m^N ||OO* chi_m||^2 <= poly(beta) exp(-c beta^2).

Pointwise sectors are those of the same actual full transfer at each placement. The second inequality is the R136 literal winding trace plus native electric-spin mark, not a putative uniform gap. Its denominator remains Z. Integer N, all positive eigenvalues; the matched full transfer has compact injective positive operator and smooth eigenvectors at each admitted cutoff. Both bounds include all relevant Fock parities.

For a real internal propagation t in [0,N/2], define the symmetric actual relative Gram

    G_t(j,i)=(lambda_i lambda_j)^(-t/2) <O zeta_j,L_c^t O zeta_i>.

At t=0 this is precisely the local Gram. Integer t is the stated native transfer power on this internal charged leg; fractional t is a positive spectral power diagnostic, not a fractional lattice path-integral identity. Let p_i=lambda_i^N/Z. The new estimate is

    sum_(i,j phys) sqrt(p_i p_j) |G_t(j,i)|^2
        <= M_n^(1-2t/N) M_c^(2t/N),                    (1)

with the endpoints interpreted directly (if a moment vanishes all corresponding entries vanish). In particular, on 0<h=log(lambda_i/lambda_j)<=H,

    sum p_i |G_t(j,i)|^2
        <= poly(beta) exp(-2c beta^2 t/N + NH/2).       (2)

This price uses the symmetric thermal weighting, not R136's oriented quarter-circle estimate. Take the minimum when both are applicable. At t=N/2 the exponential suppression rate doubles relative to the quarter-circle estimate; at small positive t the true additional range is *not* restricted to t=N/4. There is no assertion that the full active H' band is covered at every t.

## 2. Finite index proof and infinite Schatten passage

Take finite charged and physical spectral projections Q,R respectively. In the rectangular charged-output/physical-input basis C_t=Q L_c^(t/2) O L_n^(N/4-t/2) R, no naked inverse at either endpoint or anywhere in the interval. Direct multiplication yields

    ||C_t||_4^4 = ||C_t* C_t||_HS^2
      = sum_(i,j in R) (lambda_i lambda_j)^(N/2-t)
         |sum_(m in Q) mu_m^t overline(O_mj) O_mi|^2.

Thus the left side of (1), with these finite cuts in source and external state basis, is exactly ||C_t||_4^4/Z. At t=0, compression cannot increase the S4 norm. The full-output map O L_n^(N/4) exists in S4: for a finite R and full output, quartic expansion yields

    ||O L_n^(N/4) R||_4^4
       = sum_(i,j in R) lambda_i^(N/2)lambda_j^(N/2)
                              |<O zeta_j,O zeta_i>|^2
       <= sum_(i in R) lambda_i^N ||O*O zeta_i||^2 <= Z M_n.

The inequality is scalar AM-GM and symmetry of the squared entries, followed by full Bessel on the smooth core. For a tail R'-R the same moment tail proves convergence in S4. At t=N/2 apply exactly the dual charged argument to O* L_c^(N/4)Q, full output, bounded by Z M_c; project to physical only after taking its full norm. Its adjoint gives the required rectangular endpoint. No cyclic trace manipulation with unbounded O beyond finite index expansions.

For finite Q,R consider the entire matrix family

    C(z)=Q L_c^(Nz/4) O L_n^(N(1-z)/4) R, 0<=Re z<=1.

The imaginary exponents on the left/right are diagonal unitaries on the relevant finite cuts. The boundary norms on Re z=0 and 1 are the same as C(0), C(1). For any fixed finite dual rectangular D with ||D||_(4/3)<=1, z -> Tr(D* C(z)) is holomorphic on the strip and bounded (the real exponents vary in a compact interval; imaginary factors are unitary). Schatten duality and the scalar three-lines theorem give |Tr(D* C(theta))| <= ||C(0)||_4^(1-theta)||C(1)||_4^theta. Taking the finite dual supremum proves log-convexity for each real theta=2t/N. Raise to the fourth power and divide by Z, using the endpoint estimates and common normalization.

For actual convergence, take increasing paired finite cuts Q_k,R_k. The two endpoint operators on the full rectangular space exist in S4 by the preceding positive moment tails and both projections converge strongly to their sector identities. Thus the difference of two endpoint compressions goes to zero in S4 (approximate a Schatten operator by finite rank and use strong convergence of orthogonal projections). The finite differences C_{k'}(z)-C_k(z) satisfy the same boundary-unitary relation and log-convex bound in their common larger finite rectangle. They are Cauchy in S4 at every theta. Their S4 limits at t have the displayed eigenbasis entries, because each individual m,i eventually belongs to the cuts. The products C_k(t)*C_k(t) converge in HS by Schatten Holder. Their entries also converge to the genuine spectral matrix elements: for t>=0 the positive bounded L_c^t acts on the genuine O zeta_i and O zeta_j, with the two finite positive lambda factors. This does not require a claim about O* on an arbitrary vector or a spectral trace swap. We obtain (1) in the actual infinite gauge Hilbert space. If an endpoint moment is zero the associated columns or rows vanish since all eigenvalues and Z are positive (alternatively take a limit of the positive endpoint norms). Multiplying a strict entry by p_i/sqrt(p_i p_j)=exp(Nh/2) yields (2).

## 3. Original spatial/spectral physical cost and vanishing-time range

For the complete fixed local charged roster, multiplying any constituent by its actual scalar coefficient costs poly(beta). Relative and midpoint placements retain their actual matching external indices, never identify their vectors. As each constituent G_t(j,i;x) is independent of the spatial profile, full normalized spatial Parseval followed by finite Cauchy–Schwarz gives (2) also for the actual soft paired cosine/sine spatial sum, including the bounded half-cell averages H_tau*. If only the four R136 charged components are used, no application is made to a neutral Haar leg. For any additional exact charged decomposition of that leg, provided its two fourth moments satisfy the same bound and the literal strict entry is unchanged at t=0, the same theorem applies componentwise without the neutral exception.

In the actual bounded strict band h<=H0, the R127 measure cost satisfies dD<=C p_i/h, sigma<=C h, K_W<=C. Hence the true K_W sigma^2 dD squared norm of the propagated source combination obeys (2) times a uniform constant. The existing R135 actual W^5 error remains a separate estimate at t=0 and the actual collision contacts remain unchanged; no replacement by G_t with t>0 is made. These are bounds on a real diagnostic, not smallness of the bare Ward vector.

On fixed physical P, h<=C W~1/N, NH/2 bounded. With beta=K_beta log N (K_beta>0 fixed), choose t=A N/beta, for any fixed A and sufficiently large N so t<=N/2. The right side of (2) is

    poly(beta) exp(-2 c A beta + O(1)).

By taking A large relative to the desired power and c,K_beta this is O(N^-q) for any preassigned fixed q. Rounding upward to an integer retains the bound and satisfies t<=N/2 cofinally. The literal physical internal separation at that time is a t=O(P/beta)->0 for fixed P. For t>=N/beta^(1-delta), fixed 0<delta<1 and t<=N/2, (2) gives genuine superpolynomial attenuation. More generally the correct external band is set by -2c beta^2 t/N+NH/2 (negative by a sufficient margin); this does not automatically cover h up to H'=sqrt(W^3/B0) nor joint P~sqrt(N) calendars.

## 4. Sharp limitation of this moment mechanism, not an actual Wilson counterexample

Take a two-sector comparator with neutral L_n=1 and charged scalar L_c=r in (0,1), O=1 between them (or the full selfadjoint flip between the two sectors). Original neutral normalization Z=1. Then M_n=1, M_c=r^N, G_t=r^t and (1) is exact equality for the single tied neutral diagonal entry. In a two-dimensional neutral space choose L_n=I (ties) and O nonzero between both columns; again thermal suppression need not imply a small instantaneous Gram. To exhibit a *strict* pair, take neutral eigenvalues 1 and q with q^N fixed in (0,1), charged mu=r, O=(1,1). The moment quantities stay bounded when r^N=exp(-c beta^2), and the strict instantaneous offdiagonal G_0=1 independent of r. At internal t=1, r=exp(-c beta^2/N) approaches one on the actual logarithmic calendar, so G_1 tends to one too. This finite algebra comparator is not an actual original Wilson transfer, a contradiction to D06 or a new G. It shows why a genuine source-specific estimate on the remaining instantaneous or one-step virtual overlap, not thermal winding suppression alone, is essential.

Verification files contain finite exact algebra for the exponent weights, positive time price and rational finite matrix log-convexity controls. The analytical Schatten proof is independently reviewed, not claimed to be end-to-end formalized in Lean.

## 5. Asymmetric thermal split improvement (independent AI referee observation)

The independent R137 mesoscopic referee observed an exact stronger version of (2). For s in [0,N/4] put B_s=L_c^s O L_n^(N/4-s), i.e. C_{2s} above; the S4 interpolation just proved gives

    ||B_s||_4^4 <= Z M_n^(1-4s/N) M_c^(4s/N).

Write a=min(t,N/4), b=t-a, so a,b belong to [0,N/4] and a+b=t. Work on the same finite rectangular compressions first; their product B_a* B_b is exactly

    L_n^(N/4-a) O* L_c^t O L_n^(N/4-b)

with the common charged spectral cut. Schatten Holder bounds its squared HS norm divided by Z by

    M_n^(1-2t/N) M_c^(2t/N).

The original strictly oriented weighted source squared entry is obtained from the corresponding squared product entry divided by Z by multiplying

    (lambda_i/lambda_j)^(N/2+b-a).

Thus (2) improves to

    sum_(0<h<=H) p_i |G_t(j,i)|^2
      <= poly(beta) exp(-2c beta^2 t/N + k(t) H),
    k(t)=N/2-min(t,N/2-t) = max(N/2-t,t).

At t=N/4 this recovers exactly the prior R136 oriented exponent NH/4 and at N/2 k=N/2. Among all nonnegative splits with a+b=t and a,b<=N/4 the stated split minimizes the exponent. All domain and actual spectral-entry limits follow from the same S4 approximation for both factors. No extra moment or physical source hypothesis is imported; the derivation is separate independent-review credit.

## 6. Bounded actual constituents: oriented interpolation with the charged partition alone

There is a stronger bounded-only version. For magnetic clover and full relative CAR flip, O is a uniformly bounded colored multiplier (R136 §2, with the genuine R117 Cholesky bound). Let M=||O|| on the full gauge/Fock space and Z_c=Tr_adj L_c^N. R136 (4a) gives Z_c/Z<=C exp(-c beta²) for the original actual sector. Do not apply this bounded argument to raw P, a_P*, or the new Haar gradient without additional proof, as their spin symbols may be unbounded.

For the finite spectral rectangles, interpolate the Hilbert–Schmidt norm of the analytic physical-output/physical-input family, with common charged Q and physical R,

    F(z) = R O* Q L_c^(Nz/2) Q O R L_n^(N(1-z)/2) R, 0<=Re z<=1.

At Re z=0, the imaginary powers have unit norm on the cuts. The two O factors have bounded norms, and the right physical L_n^(N/2) factor has HS norm <=sqrt(Z). At Re z=1, place the positive charged L_c^(N/2) inside the product as the HS factor, with both bounded O factors and remaining unitary imaginary powers; ||F||HS<=M² sqrt(Z_c). The scalar three-lines theorem against the finite HS dual unit ball interpolates between these bounds. For real theta=2t/N the squared normalized HS norm is at most M^4 (Z_c/Z)^(2t/N). Since t and N/2-t are nonnegative, matrix elements of the cut F(theta) converge to the actual spectral matrix product (bounded O); Fatou on the countable physical squared entries gives the upper bound without unbounded inverse or trace cycle. It is exactly the weighted input-oriented sum for lambda_i^-t <O zeta_j,L_c^t O zeta_i>. The symmetric G_t adds ratio exp(t h) in its squared entry on a strict pair, giving

    sum_(0<h<=H) p_i |G_t(j,i)|²
      <= M^4 (Z_c/Z)^(2t/N) exp(t H).                      (3)

For bounded O this improves (2) and the general asymmetric refinement throughout t<=N/4 and matches its external price for larger t. In particular as H=o(beta²/N), any internally propagated t=A N/beta with sufficiently large A has prescribed polynomial attenuation, while the t=1 microscopic moment is not forced to be small by this interpolation. The moments and scalar coefficients of the actual magnetic and flip rosters remain as stated, and actual contacts are unchanged. The independently reviewing agent suggested the bounded-only oriented family; the full [0,N/2] version uses the actual zeroth charged partition rather than a quartic norm endpoint.
