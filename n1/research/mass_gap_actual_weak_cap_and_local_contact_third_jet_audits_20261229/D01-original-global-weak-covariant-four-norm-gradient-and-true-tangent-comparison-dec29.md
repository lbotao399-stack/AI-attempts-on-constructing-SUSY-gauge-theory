# Actual uniform weak-cap covariant ℓ⁴ gradient bound and sign-semigroup local tangent comparison

Research only. This pays a deterministic donor previously missing in quaternion rank coarea **93a8c1ce98c739b1c45495c8468de56fd9928115**, local direct-null tangent **51976a4b1462a47a006dd26e6fcce77b573160ed**, using only actual bare adjoint Wilson half-overlap, global weak plaquette, explicitly ultrasoft pure chiral test vectors. It is NOT a bound on arbitrary rough interacting fields or all original direct null directions. Original U01 exact finite sign formula/gap modules `ActualU1AdmittedPolarityU01.lean` ce151bafdee8f46d499d0b1c4b1650eee31f143a, `ActualU1PolarityConvergenceU01.lean` b555862dee5859a6be542bac91b55e98d59faeff, `ActualU1WilsonGapAlgebraU01.lean` 13a0c68c6bcc77a214ec0941e67f18c3f35a416e; actual nearest Wilson shift/Γ and original all-axis AP regulator. All paths on cover, actual edge transports adjoint and spin AP signs, counting ℓp norms. Fixed physical period d and plateau a=a_N, x_N. No score.

## 1. Covariantize translation-invariant matrix kernels using actual path sorting, no new observable

For a free translation-invariant matrix kernel f(z) on infinite lattice with summable moments define C_U(f) by evaluating each lifted translation with a canonical coordinate-ordered parallel transport along that lifted path and AP seam signs, spin matrices commuting with color; periodize by sum on lifts. This is a proof-only operator for comparing actual D_U, not replacement of physical observer. Each individual translation is a unitary color transport/twist, so for every counting ℓp, 1≤p≤∞,

 ||C_U(f)||_{p→p}≤ Σ_z ||f(z)||op.

On entire actual bare gauge field assume max fundamental plaquette chord≤δ, below fixed original admitted cap. Adjoint chord ≤Cδ. Product path concatenation vs canonical direct path differs by at most C(|z|+|w|)^2 elementary exchanges, including cancellation of backtracks (sort coordinate steps). Unitary transport telescoping gives norm ≤Cδ(|z|+|w|)^2, and identical spin sign by true lifted winding. Thus actual operator bound

 ||C_U(f)C_U(g)−C_U(fg)||_{p→p} ≤ Cδ M_2(f)M_2(g),
 M_2(f)=Σ_z(1+|z|)^2||f(z)||.

Here fg means convolution/composed free matrix multiplier with its order preserved, not scalar multiplication unless scalar. No gauge-fixing assumption. Exact nearest-neighbor covariant gradients ∇_μ=T_μ−I and physical finite-range Wilson H_U=Γ(W−1+A) are precisely C_U of their free counterparts. T_μ is true signed adjoint forward shift, W=Σ (I−(T+T†)/2), A=Σγ_μ(T−T†)/2.

## 2. Actual overlap D_U differs in ℓp op from free-symbol covariantization by O(δ), using grouped finite-range powers

Choose fixed M≥||H_U||, actual fixed-cap Wilson gap makes A_U=1−H_U²/M² self-adjoint with 0≤A_U≤qI, fixed q<1. Same A_0 free gap. A_U^j range≤2j. Group actual matrix entries first (not sum absolute paths): row and column ℓ1 bounds ≤C(1+j)^2 q^j by fixed support cardinal O((1+j)^4) and op q^j, hence ℓp operator bounds same. Free A_0^j convolution moment2 ≤C(1+j)^4 q^j, by grouped free kernel and same range. Actual A_U−C_U(A_0)≤Cδ by product defect for H. Set E_j=A_U^j−C_U(A_0^j). Exact recursion

 E_{j+1}=A_U E_j + (A_U−C_U(A_0)) C_U(A_0^j)
                          + C_U(A_0)C_U(A_0^j)−C_U(A_0^{j+1}).

Last two costs ≤Cδ poly(j) q^j. Unroll using actual grouped powers A_U^{n-1-j} ℓp norm poly(n-j)q^{n-1-j}; E_n bound ≤Cδ poly(n)q^{n-1}. Importantly no exponential path absolute count or global-volume factor. Now physical sign H_U = (H_U/M) Σ c_j A_U^j with binomial 0<c_j≤1, and same free series. Multiply H_U and covariantized free products, additional defect ≤Cδ poly(j)q^j. Summing proves

                  ||D_U−C_U(D_0)||_{p→p}≤Cδ.                       (1)

Uniform all side n, all p in [1,∞], fixed original gap; D_U=(1+Γ sign H_U)/2 literal actual. Infinite free polynomial kernels periodize exactly AP, and sums converge in lifted moments. This is a local weak curvature operator approximation not an assertion of small actual global gauge potentials or invertibility of physical D.

## 3. Free regularized inverse multiplier and genuine covariant gradient ℓ⁴ control

Free normal D_0(p) smooth periodic symbol (Wilson sign gap), c²(p)=D_0†D_0 scalar, only zero at p=0, c²∼|p|² near and positive off. For m∈(0,1) define free multipliers

 R_{μ,m}(p)=(e^{ip_μ}−1) D_0(p)†/(c²(p)+m²),
 E_{μ,m}(p)=(e^{ip_μ}−1) m²/(c²(p)+m²).

Then e^{ip_μ}−1=R_m D_0+E_m exactly. For some fixed K, M_2(R_m)≤C m^-K by smooth derivative bounds of order 8 and Fourier integration by parts (dimension4, choose order >6; crude K fine). The sharper E kernel ℓ1 bound is ≤C m. To prove: partition near p=0 into smooth inner ball radius O(m), dyadic shells radius r≥m, high region. Inner E derivative order k ≤C_k m^{1-k}, shell derivatives ≤C_k(m²/r)r^-k since c² vanishes quadratically; high region all derivatives O(m²). Compactly supported multiplier on ball size O(r) with derivatives A r^-k has Fourier coefficients ≤C A r^4(1+r|z|)^-6 by rescaled integration by parts; sum on z gives ≤C A. Inner mass Cm; shells Σ Cm²/r≤Cm; high Cm². This free uniform ℓ1 estimate remains valid under AP periodization. Apply covariantization/product defect and (1):

 ||∇_μ^U v||_{ℓ⁴} ≤ C m^-K ||D_U v||₄ + C (m+δ m^-K)||v||₄.       (2)

Increase K fixed if needed for product error, sum four directions. Actual D in right side, not naive continuum. In particular for normalized v (ℓ² norm order one) on globally weak class δ≤x_N^-b and ||D_U v||₂≤a x_N^-c with fixed b,c>0, one has ||v||₄≥V^-1/4||v||₂≥C_d a, ||D v||₄≤||D v||₂. Choose m=x_N^-η with ηK<min(b,c). Then both residual ratio and curvature/error terms tend to zero as inverse polynomial, yielding

                  ||∇_U v||₄ ≤ o(1)||v||₄.                       (3)

Actually the argument needs only ratio ||Dv||₄/||v||₄→0 at polynomial rate. This is deterministic uniform weak-plaquette donor, no local rare flag weighting or all-field coarea. The actual direct-null approximate norms previously only aP (or a/β times wave) do NOT imply this ultrasoft residual hypothesis; keep explicit. Rough separated localized proofs remain separate.

## 4. Uniform actual Wilson sign-semigroup ℓ⁴ control derived from gap and locality, not assumed

|H_U|=M(1−A_U)^1/2 is exponentially local uniformly via its absolutely norm-convergent binomial power series and range/q^j bounds above. The same for sign H_U. For weight w_x(y)=e^{θ dist(x,y)} on actual torus, weighted conjugation difference of |H| on ℓ² is ≤Cθ by kernel exponential and |w(y)/w(z)−1|≤θ d(y,z)e^{θ d}; choose fixed θ small relative Wilson gap h0. Generator w|H|w^-1 has real part ≥h0−Cθ>0. Finite-dimensional differential energy estimate yields ||w e^{-t|H|}w^-1||₂≤e^{-c t}. Use center x=y for each matrix element to get kernel bound C e^{-ct}e^{-θd(x,y)}, row/column ℓ1 exponential in t, hence uniform ℓ⁴ operator bound C e^-ct. This is actual H_W semigroup only, not unproved physical overlap semigroup.

For pure Weyl chirality v, Γv=σv, actual D=(1+Γ sign H)/2 gives sign H v=−σv+2Γ Dv. Thus wrong sign spectral projector satisfies ||Π_wrong v||₄≤||Dv||₄ (up to sign Γ). Also H v=−σ v+Γ(W+A)v; exactly

 (|H|−1)v= sign H ·Γ(W+A)v −2σ Γ Dv.

Sign H ℓ⁴ uniformly bounded, and ||(W+A)v||₄≤CΣ||∇v||₄ (backward shift norms same). Under (3) and residual ratio, ||(|H|−1)v||₄≤ε_N||v||₄ with ε_N→0 inverse polynomial. Duhamel with scalar generator 1 and actual semigroup then gives

 ||[e^{-t|H|}−e^{-t}]v||₄≤C ε_N (1+t)e^{-c' t}||v||₄,
 ||e^{-t|H|}Π_wrong v||₄≤C ε_N e^{-ct}||v||₄.

Everything finite cutoff, actual covariance and paired structure preserved. No bare D inverse/gauge probability needed.

## 5. Actual opposite pure-Weyl tangent approximates local ideal quaternion map in global ℓ² over link directions

Let p,w actual pure opposite chiral quaternion lines (two complex paired columns each; apply norms to finite components), satisfying weak/residual conditions above for BOTH. For each actual fine link e and unit adjoint generator b, bare sign derivative exact by spectral divided differences:

 δ sign H = 2∫_0∞ [ e^{-t|H|} Π_+ (δH_e,b) Π_- e^{-t|H|}
                         + e^{-t|H|} Π_- (δH_e,b) Π_+ e^{-t|H|} ] dt.

Actual δD=Γ δsign H/2. The expected bands of p,w are opposite, so one summand is main and the other uses both wrong projections. Replace main semigroup vectors by e^-t p,w using §4. The derivative δH_e,b is supported on the true two endpoint stencil with norm C independent e,N. Squared sum over x,μ,b of each local bilinear error bounded by C||p_t−e^-t p||₄²||w_t||₄² (and corresponding other term) by Hölder in site sum and finite shifts; wrong projections similar. Minkowski in link ℓ² and t integral with exponential bounds gives

 || (w† Γ δD_e,b p)_e,b − ½ (w† δH_e,b p)_e,b ||_{ℓ²(links,b)}
                          ≤ C ε_N ||p||₄ ||w||₄.

For pure w chirality, Γ in actual derivative only overall fixed sign if one instead uses w†δD p. In δH=ΓδX, factor similarly. Actual λ integration ∫e^-2t dt=1/2. Nearest Wilson δX=W part preserves chirality hence scalar δW matrix element exactly zero; δA link (x→y=x+μ) has two endpoint terms with same sign after differentiating T and T† (anti-Hermitian generator): up to overall sign from Γ, ½[w_x†γ_μ t_b U_xy p_y + w_y†γ_μ U_xy† t_b p_x]. Transport w_y,p_y back to x and replace by their x values with error global ℓ²≤C(∥∇p∥₄∥w∥₄+∥p∥₄∥∇w∥₄), by actual covariant ∇ and unitary transport. Thus true ideal tangent at each site/color b/direction μ is, up to fixed norm/sign convention, ½ w_x† γ_μ t_b p_x, whose Weyl quaternion representation is exactly the difference bar w_a q_μ p_c−bar w_c q_μ p_a of rank algebra note (actual q_μ orthonormal spin direction; common factor). Summing global HS link-map errors gives o(||p||₄||w||₄). This is a real deterministic actual→ideal comparison on the above global weak ultrasoft PURE opposite modes, not automatic for direct-null V,r whose wrong chiral components may require additional weighted comparison. If only approximate chirality, an explicit separate ℓ⁴ small wrong-chiral bound suffices for linear tangent errors by exact uniform local sign derivative bounds; no such bound is inferred merely from global ℓ² smallness.

## 6. Conditional color co-visibility and unheld corners transfer; no automatic rank lower

If actual ideal maps M_b(x) satisfy ∑_{x,b}||M_b(x)||HS² ≥c0 ||p||₄²||w||₄² for c0 fixed (genuine color/spin co-visibility hypothesis), global error estimate shows a site/color with actual 4-direction map close relative to its nonzero ideal norm and λ≳V^-1/2||p||₄||w||₄≳a^4 on normalized modes. To see one can get BOTH size and relative closeness, discard maps where error >small multiple of ideal norm; their squared ideal sum ≤constant times total squared error=o total. Remaining good norm sum still ≥c times product, and choose largest among O(V) maps. Exact quaternion rotation-difference rank2 lemma now gives two actual link directions with lower ≳λ PROVIDED those two unheld binary variables accessible. No implication that all modes have the color lower: same Cartan color alignment can give all M zero, and separated modes can have little overlap.

One way to handle held first tree links in such conditional class is to choose the positively oriented corner of every actual centered fine cell (where four positive outgoing links cross cells, never internal held tree). For every x in a cell transport p,w along a fixed path of length ≤C L to this corner y. Since gradient ℓ⁴ relative small, sum over all x of difference to transported corner values to fourth power ≤C_L||∇p||₄⁴ and same for w (fixed cell multiplicity and path length). Transport is common adjoint color rotation, so total quaternion ideal map norm over b,μ invariant. Hence ideal map aggregate after corner replacement differs global ℓ² by o(||p||₄||w||₄); repeated positions simply L⁴ copies per corner. This supplies corner ideal sum lower on the SAME mode class. The earlier actual tangent global error restricts to corners, still o bound (constants fixed L). If corner outgoing links all binary unheld on chosen witness set, or the ideal sum lower remains after discarding transition-held corners, rank2 transfer via chosen two links is valid. No claim actual weak-cap global field ensures every corner's coarse discrepancy and clip status binary; actual transition restriction/weighted rare treatment separate.

This derives the previously missing deterministic weak-case gradient/semigroup comparison and conditional local tangent lower from explicit true color co-visibility and ultra-low residual. It does not establish those actual source-weighted class assumptions universally, or the approximate-direct-null wrong-chiral bound, or regular trace high complement and arbitrary sharp low error. No U07/U09/D01 grade.

## 7. Actual direct-null (and sufficiently near direct-pair) lines DO satisfy the required relative ℓ⁴ residual and chirality, by their diffuse observation columns

This removes a major hypothetical condition for the actual balanced A chart. Take direct paired low line as in nearzero cofactor **c2a82e0e3a048e7e97b5febb35f1246ebde381f3**, height h, actual unit paired R0=(r,z), L0=(L_f,L_g), V=A_F† L0=(L_f,B_-†L_g), reference gap c_H≥x_N^-K. Assume h=0 (exact null) or h≤a^{1+ω} for some fixed ω>0; all other actual direct colour/visibility assumptions untouched. Exact equations

       r_+=h L_f−B_+†z_+,      P V=h r,
       ||z||HS+||L_g||HS≤P_N √a,

where the last follows from the same reference-gap lower and B op²≤aP_N (h≤small√a), and r,L_f,V norm order one as previously proved. Actual *physical direct B* has max site column HS≤a^{5/2−o}, from its literal probability path factors and waves (no fitted T substitute). Thus pointwise B_+†z_+ and V_-=B_-†L_g have site norm ≤P_N a^{3−o}. On fixed d, ℓ⁴ counting norms of each ≤V_fine^{1/4}P_N a^{3−o}=P_N a^{2−o}. Hence for p=P_-r, w=P_+V=L_f,

 ||r_+||₄≤C h+P_N a^{2−o},   ||V_-||₄≤P_N a^{2−o},
                 ||p||₄,||w||₄≥C_d a

since pure components retain norm order one. Wrong-handed ℓ⁴ parts are relatively exponentially small (h/a≤a^ω). Actual D=P_-+ΓP, so Dr=r_+ and DV=V_-+hΓ r exactly. With fixed-gap actual D ℓ⁴ op≤C, it follows

 ||D p||₄≤C||r_+||₄,     ||D w||₄≤C||V_-||₄ + h||r||₄.

Divide by respective pure norms. First ratio ≤P_N(a^ω+a^{1−o}); second similarly (||r||₄≤C and ||w||₄≥C_d a). This is the true relative ℓ⁴ residual hypothesized in §§3–5, far stronger than using global ℓ² estimate ||Dr||≤aP on these diffuse observation-generated wrong-chiral components. Thus on actual globally weak δ≤x_N^-b reference-gap-good direct-null/sufficiently-near paired line, (3)–(5) apply to these actual p,w with inverse-poly small errors, without imposing independent bare ultrasoft condition. The nearzero threshold h here is DIRECT A height, not bare physical overlap scale.

To return actual tangent from pure vectors to V,r, uniform actual one-link sign derivative has kernel exp in both distances to link (proved cyclic note §5). Hence for any u,v, the collection of matrix elements over all link Lie basis variations satisfies

 || {u† Γ δ_e,b D v}_{e,b} ||ℓ² ≤ C ||u||₄ ||v||₄,

by pointwise product of the exponential convolutions of |u| and |v| on link sites, Hölder, bounded valence. Wrong-handed ℓ⁴ estimates above pay difference between V,r and w,p in precisely this norm relative to ||p||₄||w||₄. For actual direct low pair at center, choose local Kato frame of P with ∂r=δP r on external direction; this identifies (1) in local direct-null tangent note as exact low-to-low derivative even when h>0 (no arbitrary internal frame term, at center use Kato/polar frame with the prescribed first derivative). Observer mutation contribution on each unheld link bounded by P_N a^{3−o}(||local r_-||₂+||local L_f||₂) as before, since z,L_g same √a poly. Summing squared over all unheld link directions gives ≤P_N a^{6−o} by bounded halo multiplicity. Its ℓ² norm P_N a^{3−o} is exponentially small relative to ||p||₄||w||₄≥C a². Thus the ACTUAL physical direct A low-pair tangent family on unheld raw directions differs from local ideal quaternion family in global ℓ² by o(||p||₄||w||₄) on this explicitly globally weak class, with no unproved gradient/semigroup or approximate chirality condition on these actual near-null vectors. Need actual ideal color/spin co-visibility (could fail) and binary eligible corner witness set, and true rest/likelihood chart margins for quantitative coarea. No deduction all original fields globally weak or all low pairs h below given threshold; rough and color-aligned/orthogonal geometry remains.
