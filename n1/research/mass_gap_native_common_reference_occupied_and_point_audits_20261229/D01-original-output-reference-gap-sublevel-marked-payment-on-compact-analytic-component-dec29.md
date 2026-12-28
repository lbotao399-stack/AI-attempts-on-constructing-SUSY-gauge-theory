# Actual output reference near-zero: fixed-cutoff analytic limit and original marked bad-gap bound

Research only. Removes the fixed reference-gap assumption in the localized balanced singular-compression payment **184befb0080288781be85a3f6ac57c15fe7de361** on a specified compact subset of the original identity-connected weak OUTPUT chart. Not all output components, no uniform period or arbitrary repair branches. Primary [Bands] **f7332454fb005e30cec2a97a8cb97eaced2631b5** (1)–(6), actual all-axis AP hierarchy; [Action] **6d9d9c3…** §2(4), [Inverse] **f12ef0115a40495304f9fa842698258455c299b8**, [Products] **cbd49ed9fdf7295ae6f73b539d1163f0c75be4c6** Thm2 and **6e9b4c707fe61b3e652d119cd70eb058fc749b41** (6),(9), [Density] **d9614…** (1); signed all-rank mass positivity **b87b96298ade457163aa596e13ec1e31bd843bfa**. Same actual original comparison/history and brackets before vacuum. Fix retained s,d on one chosen plateau; all constants here may depend on these fixed data.

## 1. Actual width limit of reference projection on fixed output lattice

Use actual width M=M_{s,N}=a_s/a_N→∞ and the appropriate Bands(1) option (original reference measured box j=1, θ_M=2/(M+1); same limit argument works if the actually fixed option is j=4, θ_M=1/M, not a replacement between them). The normalized c_θ=lim Mθ_M equals 2 or1 respectively.

In the actual alias formula (2) write t_r=p+2πr, q_r=t_r/M. For fixed r, 
 h_M(q_r)→h_∞(t_r)=∏_μ sin(t_{r,μ}/2)/(t_{r,μ}/2);
 θ_M sin q_r/(ω(q_r)+k(q_r))→2 c_θ t_r/(t_r·t_r).
Use nonprincipal r≠0 on the centered p cube and the smaller complex strip of Bands proof. Its absolute alias majorant C∏_μ(1+|r_μ|)^−2 is uniform, with denominators separated there (some real alias component at least π). Truncate nonprincipal |r|∞≤sqrt M: tail sum ≤C M^-1/2 uniformly (one coordinate tail of the product). On remaining aliases, Taylor
 sin q=q+O(|q|³), ω+k=(q·q)/2+O(|q|^4),
 relative remainder O(|q|²) since |q·q|≥c|Re q|² on the nonprincipal cone, and
 h_M(q)=h_∞(t)∏[(t_μ/2M)/sin(t_μ/2M)].
The last factor =1+O(|q|²) uniformly also at zeros of h_∞. Since |q|≤C M^-1/2, the termwise difference is O(M^-1) times the same summable majorant (including Mθ_M−c_θ=O(M^-1)). Thus nonprincipal sum u_M→u∞ with uniform O(M^-1/2) on the smaller strip.

For the principal alias use removable variables d=M sin(p/M), D=M²(ω+k), A=Mθ_M h_M(p/M)^{2j}, and H of Bands(5). Uniform convergence to d=p, D=(p·p)/2, A=c_θ h_∞(p)^{2j}, ω−k→2 holds with O(M^-1) on compact cube-strip. Denominator H in (5) uniformly separated by Bands proof on a smaller strip, so not necessary to divide at p=0. Formula (3) now gives actual flat projection P_M(p)→P_∞(p) with uniform O(M^-1/2) on that strip. Centered alias seam representatives differ only in already controlled tail; periodic symbols agree as in Bands. Cauchy contour shift coordinatewise yields Fourier coefficient difference absolute ≤C M^-1/2 e^(-c |x|_1), fixed positive rate and its ℓ¹ sum.

Actual Bands §3 uses these Fourier coefficients of 2P_M−1 transported along the original covariant paths, with actual AP periodization. For fixed finite output lattice, each real transport unitary, so actual covariant Hermitian band matrix converges uniformly in operator norm O(M^-1/2) for real links. Its gap on small-collar weak chart uniform by Bands (sorting plaquette commutator bound), hence positive projections H_M=P_M(U_s) converge to H_∞(U_s) with operator error O(M^-1/2) by resolvent identity and common local contour. No change of original reference. Limit transported matrix and projection are real analytic in output links: exponential path sums converge on a local complex neighborhood, then gapped contour. Use actual branch without repair where H_M=P_M(U_s); other repaired H not inferred.

Put D_{H_M}=(1+Γ(2H_M−1))/2 with singular floor c_M. This is the actual algebraic reference operator of 2cab3…, not physical bare D. It and limiting D_{H∞} have norm≤1 and ||D_{H_M}−D_{H∞}||≤C M^-1/2. At identity allowed finite all-four AP output momenta p≠0, v∞(p) finite (above alias sum), so P∞ is graph over plus and reference singular value (1+|v∞|²)^-1/2>0. Hence det D_{H∞}(I)≠0 on that fixed finite output lattice.

## 2. Finite compact analytic sublevel estimate (no uniform period claim)

Choose K a compact subset of the connected open genuine output small-collar domain containing identity on which these formulas/analytic gap hold and output reference is unmodified U_s. K may be large inside this component, not all output records. Let F(U)=|det D_{H∞}(U)|², real-analytic, not identically zero on this connected domain. Fixed compact sublevel Haar estimate

           Haar {U∈K:F(U)≤δ} ≤ C_K δ^α,     some α>0            (1)

follows by an elementary local finite cover: at each point of K some finite derivative is nonzero by analyticity and identity principle. Choose a direction with nonzero pure derivative of that order (polarize nonzero homogeneous derivative), then a small aligned chart box with absolute directional m-th derivative bounded below c>0. For every slice along this direction sublevel length ≤C_m (δ/c)^{1/m}: choose m+1 separated sublevel points with spacings ≥constant times its measure (by successive quantiles), then divided difference mean value bounds c by C_m δ / length^m. Integrate over other directions, Haar coordinate Jacobian bounded on box. If m=0 the sublevel empty locally below threshold. Finite cover gives α>0 and constant, both depend on fixed K and output dimension. No quantitative claim for growing period or arbitrary components.

If c_M(U)<ε, some singular value D_{H∞}(U)≤ε+CM^-1/2; all others ≤1. Thus F(U)≤(ε+CM^-1/2)^2. Width M grows exponentially with x_N along actual final plateau at fixed s, hence for any fixed K₀>0 threshold ε=x_N^-K₀ eventually dominates width error, and

  Haar {U∈K:c_M(U)<x_N^-K₀} ≤ C_K x_N^{-2α K₀}.              (2)

This is the reference sublevel only, not bare inverse moment. It avoids an unsupported uniform reference gap or analytic nonidentity on other components.

## 3. Original signed marked density pays bad reference gap, and localized class elsewhere

Use the actual single original pure signed uniform mass mark with bare weight a_N/a_s, divided by actual ∏λ (same-history physical fit). This is a fixed bounded physical mass reference vector (up to uniformly bounded exact orientation corrections) by original Inverse as in separated null-core note. Single charge-two scalar subtraction zero. Original fixed-level coefficient density bound (actual Density/Products, unit test/profile and full ket) gives a uniform held-output density bound for this normalized signed mass derivative at fixed s,d. It is a bound after integrating finer histories relative to actual output Haar and recorded repair law, NOT norm of every unaveraged history.

By b87b… the signed pure degree2 mass matrix blocks of the ACTUAL full direct original coefficient are PSD at every history, even l_s=0. Hence restricted balanced failure block with U in bad reference set is dominated by the full signed positive mass block there. Projecting to actual H_M excitation basis is unitary, finite trace test at fixed s has bounded norm for every U, and positivity prevents cancellation in the finer history integration. Thus the true GLOBAL original normalized signed mass failure norm on {U∈K:c_M<x_N^-K₀}, divided by original ∏λ, is bounded by C_{s,d,K} times the output Haar volume (2), integrating the actual normalized auxiliary repair/frame law on that fixed branch. No independent p0 probability multiplication or line denominator replacement. For desired polynomial error choose K₀ large in this proof-only restriction; all physical gauges and original marked source unchanged. This is actual source-weighted payment of vanishing reference gaps on K, not just an unweighted measure estimate.

On the complementary chart c_M≥x_N^-K₀, the exact direct null equations of 2cab3… give ℓ_+,r_-≥c eventual because original B norm√q P_N is exponentially small while inverse reference floor only polynomial. Previous crude global two-micro UV bound (4),(5) of 184bef… and actual mixed F Probe (4) of separated note apply unchanged; inverse reference factors now cost at most x_N^{2K₀}, absorbed by rapid error and strict a-power localization margin 2−2γ−2ρ>0. Thus original balanced direct failure for actual ℓ¹-localized opposite null directions in K paid on both reference gap events, with NO fixed c_s>0 assumption on that compact chart. Still requires true actual localization and fixed compact K in identity-connected unmodified output domain; other components/repair/output selections, delocalized modes and full two-copy physical low spectrum unproved. No U07/U09 grade.
