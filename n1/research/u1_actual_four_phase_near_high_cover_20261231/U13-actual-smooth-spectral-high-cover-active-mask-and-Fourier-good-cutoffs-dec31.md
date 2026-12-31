# Smooth actual active masks for physical sparse high-cover geometry

This removes the need to differentiate the adaptive sharp high-shell support union in the accepted B7 Fourier smooth-window cover. It is a pointwise actual field/cutoff donor for the one-sided diffuse stationary occupation receiver (not a complete receiver; actual weak-tail derivative, full radial/canonical frame terms and low-frame occurrence remain separate). Same original bare gauge law, no new mass profile or held adaptive spectral derivative.

## 1. Smooth native band function and local trace

Original H=Gamma D, C0=m K_m Gamma Hermitian, |C0|=b(c)=m sqrt(1-c²)/sqrt(m²+(1-m²)c²). At actual near-high dyadic shell λ>=C m, λ<=h=a^gamma, choose even real smooth g_lambda(x) on massless H spectrum, equal 1 for |x| in [λ,2λ], supported on slightly enlarged multiplicative shell, 0<=g<=1, Lipschitz C/λ. Let F_lambda(x)=g_lambda(x)^2 and W_lambda=F_lambda(H). It is even in H, so W_lambda=f_lambda(C0) by exact monotone |C0| map, with f even Lipschitz C λ/m on its support and global such bound by smooth flat extension. Thus accepted B7 four-phase cover applies unchanged: W E_lambda=E_lambda, Tr W<=P V λ² on actual high square trace cap, and expected partition commutator squared <=P V λ² a^{b/2} at partition cube raw volume a^-b. Threshold active cell from that cover is ||P_S W P_S||op>=1/2.

For each deterministic support cube S_R of the smooth partition define t_lambda,R(U)=Tr(P_S_R W_lambda(H(U)) P_S_R). This is an actual nonnegative smooth function of the raw gauge field, even at native spectral crossings; no differentiation of E_lambda. On original differentiable polar chart H_j for unit real raw link coordinate j is true anchored derivative W_j B_j W_j with fixed exponential anchors and uniformly bounded coefficient op/HS, using gapped Wilson resolvent and its finite-range derivative. All j (including 3 Lie directions each link) satisfy sum_j W_j²<=C I. Haar metric Lie generator or smooth local coordinates with fixed bounded geometry equally valid.

Exact Hermitian Fréchet divided differences give
 |F_lambda^[1](x,y)|² <=C λ^-2 (F_lambda(x)+F_lambda(y))
because F=g² and g Lipschitz. In actual H eigenbasis, the Hilbert-Schmidt norm of the adjoint derivative applied to P_S satisfies
 ||D F_lambda(H)[P_S]||HS² <= C λ^-2 Tr(P_S F_lambda(H))=C λ^-2 t_lambda,R.
Indeed sum |(P_S)_{ij}|² F(x_i) collapses to Tr(P_S² F)=Tr(P_S F). This uses only smooth window, not any native eigenbasis regularity. By self-adjointness of the real spectral derivative in trace pairing,
 ∂_j t_lambda,R=Tr(DF_lambda(H)[P_S] H_j).
For any actual matrix A, |Tr(A W_j B_j W_j)|²<=C ||W_j A W_j||HS² by true bounded anchored B_j HS. Sum over all raw Lie directions j and use anchor overlap twice (one factor bounded individually) to get
 sum_j |∂_j t_lambda,R|² <= C ||DF_lambda(H)[P_S]||HS² <= C λ^-2 t_lambda,R.
This is a genuine trace derivative estimate with no inverse high spectral denominators other than 1/λ, no hidden volume factor, no coordinate-patch entropy.

## 2. Smooth componentwise exterior mask and derivative cost

Choose fixed smooth nonnegative scalar vartheta equal 1 on t<=1/4, equal 0 on t>=1/2, bounded derivative, flat on endpoints. For each possible local variation generator i, define
 φ_i(U)= product over all dyadic λ and deterministic cells R whose S_R enlarged by the required raw K log(1/a) pulse buffer contains the generator's center, of vartheta(t_lambda,R(U)).
A bounded fixed number of supports (and their buffer enlargements) meet each i at each λ because partition scale r=a^-b/4 is physically large relative log buffer. Number dyadic shells O(log(1/a)) ordinary depth. Therefore each product has only slow number of factors, not physical count.

If original active cell has op compression >=1/2, its trace t>=1/2, killing every generator touching its buffer. Thus φ_i>0 implies active generator center lies outside actual sharp high-cover H plus buffer, exactly the support needed by effective near-high metric Gram bound. No derivative of H is taken. Suppressed region of sites is contained in union of cells with t>1/4 and buffers. Bounded support overlap gives sum_R t<=C TrW, hence on actual trace cap total suppressed fraction <=P h² a^-b, physically small as b<2gamma. Thus any actual diffuse derivative/co-location fraction larger than this retains good anchors (other cutoffs still needed).

Derivative of φ_i is sum of differentiated factors times products <=1. Squaring by Cauchy costs only slow factor. A factor contributes only when t in [1/4,1/2], and influences at most C a^-b generator centers. Exact trace count #transition cells <=4 sum_R t<=C TrW <=P V λ² on actual square-trace cap. From §1, each such factor total squared gradient <=C/λ². Consequently POINTWISE on square-trace cap,
 sum_{i,j}|∂_j φ_i|² <=P a^-b sum_lambda λ^-2 #transition <=P V a^-b.
Even unconditionally its expectation obeys same bound by actual uniform mean Tr|K_m|² and expected TrW<=PV λ²; use pointwise cap for relative chart application. For field v_i bounded magnitude Pa, extra derivative HS of φ_i v_i from mask <=P a sqrt(V a^-b)=P a^(-1-b/2). In the proposed one-sided diffuse field scaling, troublesome Hessian contribution after effective high donor is a^(-2+Delta) (residual factors), with Delta=min(e,1-gamma,1-s0/2)>b_hybrid/4. Because b<2gamma, Delta<=1-gamma<1-b/2, the mask cost is strictly smaller physically. No full r² derivative count. In Bochner trace sum ∂_i V_j ∂_j V_i, components whose φ_i=0 have both component and mask derivative zero by smooth flat nonnegative plateau; only mutually active Hessian terms required. This matches prior componentwise active anchor/q_i clips, and no scalar global product over all sites.

## 3. Smooth global Fourier-good event cutoff

The high-cover sparse-union leakage requires one good original four-phase bound. Let
 Q4(U)=sum_mu ||[theta_mu,C0]||HS²,
with original deterministic periodic multiplication theta_mu, C0=m K_m Gamma and actual expected Q4<=P_N rho². Choose threshold Q*=P_N rho² a^-delta with fixed δ>0 and smooth outer cutoff equal 1 for Q4<=Q*/2, supported Q4<=Q* (take constants for old Markov threshold). Original bad probability <=P_N a^delta. The previous B7 shell leakage proof on this support is the actual deterministic bound Tr(P_H^c Eλ)<=P V λ² a^(b/2−delta) (partition and functional calculus applied pointwise). No need differentiate Markov-selected shell or H.

On smooth global inverse-density trace cap Tr|K_m|²<=C V (earlier exact exponential cap, smooth scalar cutoff as in relative IBP note), set R=D_m^-1=I+(1-m)K_m so ||R||op<=1/m, ||R||HS<=P sqrt(V). For a FROZEN actual Lie direction v with raw component sup<=P a, original finite-range Wilson/gapped polar gives ||D_v||op<=P a and ||D_vv||op<=P a² uniformly (sum local generators controlled by row/column, no physical number factor). Exact K_v=−R D_v R, and second derivative K_vv combines R D_v R D_v R with coefficient 2(1-m) and −R D_vv R. Thus
 ||(C0)_v||HS<=m ||R||op ||D_v||op ||R||HS <=P a sqrt(V)=P a^-1,
 ||(C0)_vv||HS<=P (a²/m+a²) sqrt(V)<=P a^-1/rho.
No differentiation of field coefficients (frozen second). Fixed spatial multiplication theta has norm one, hence on cutoff transition Q4 comparable Q*,
 |v Q4|/Q* <=C ||C0_v||HS/sqrt(Q*) <=P a^(-1+delta/2)/rho,
 |Hess Q4(v,v)|/Q* <=C ||C0_v||HS²/Q*+C ||C0_vv||HS/sqrt(Q*) <=P[a^(-2+delta)/rho²+a^(-1+delta/2)/rho²].
Squaring first and differentiating scalar cutoff gives P a^-2 residual cost, within the larger new Bochner squared scale a^(-4+2Delta) since Delta<1. Smooth global trace cap itself has frozen relative derivative <=P a/m and second <=P (a/m)² as already accepted (normal inverse differentiated); other spectral/canonical outer cutoffs remain separate. Original integrated Bochner cutoff identity bounds divergence via first and second frozen directions; no along-time or ∇_v v needed. Thus actual high-cover good event and actual active exterior exclusion have smooth representatives with acceptable cost on the old strong hybrid chart, not a nondifferentiable selected support.

This supplies two previously unpaid cutoff steps. Actual one-sided weak-tail radial derivative/finite-type abundance, full remaining Hessian frame/canonical estimates and actual required low geometry remain separate. No claim full one-sided receiver or gate.
