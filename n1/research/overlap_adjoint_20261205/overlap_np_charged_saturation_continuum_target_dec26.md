# From strictly positive finite index-four marks to a continuum chiral condensate test

Research-only, 26 December 2026 UTC. Input root proof overlap_np_index_four_minimal_kernel_dec26.md: for each sufficiently fine even N, actual massless all-axis AP SU2 adjoint overlap, nonempty open |index|4 exactly four complex zero modes, nonnegative and strictly positive saturated pair for any prescribed separated nonzero nonnegative f,g. Fixed-N Laplace rate β-first and uniform bare barrier do not imply continuum positivity. Goal: same selected fitted RG and fixed physical separation, no change of normalization, no grade, no repo writes.

## 1. Exact finite-to-physical chiral source identification (stronger than general mod-4 matching)

Pinned Running witness fc25eb5e0e1942bc56f8295f3e91f6762e24fed1 (overlap_running_witness_dec25.md), §6 Eq(14)–(16): pure microscopic bilinear basis v_± corresponds to M_±=X^T C P_± X/2, physical charge ±2 mod4. At finite reference level, charged transport can mix those (both have same mod4 charge); do not assume finite bare chirality preserved by fixed v_±. But witness constructs

    G_q=(∏_{j<q} λ_j)^−1 L^{3q} M_0⋯M_{q−1} → G∞,
    ||G_q−G∞||≤C_B x_q^{−B}, G∞ fixes v_++v_-,
    M_±^phys(f)=O(G∞ v_±;f).

λ_j positive (mass-sum eigenvalue) with K_q=(β_0/β_q)∏λ_j positive bounded and convergent. The G-tail is uniform in microscopic depth and periods under witness hypotheses. The old matrix at finite N is G_N^{(N,d)}; compare to limiting G∞ by splitting at fixed q, use uniform tail then convergence of each fixed-level matrix along selected cutoff subsequence, then q→∞. Do same selected volume order. At each finite N choose moving reference vector G_N^{(N,d)} v_±, not fixed bare reference v_±.

#949 Matching Eq(1) on common low stencils (blob 9c23...): bilinear unweighted microscopic coefficient map C_N=h_N^{-2} M_{N−1}^{−1}⋯M_0^{-1}, apart from a_N^4 f(ay). Therefore C_N G_N v_±=h_N^{-2} L^{3N}/(∏λ) v_± EXACTLY. Set positive mass-source calibration

    z_{N,d}=a_N^4 h_N^{-2} L^{3N}/∏_{j<N} λ_j
           = a_0^4 L^{-N} h_N^{-2} β_0/(K_N β_N).

This formula uses original reference convention and microscopic literal pure centered 1/2 spin-pair mass mark; if switching to resulting singleton vector in scheme2 use the exact Matching transportation, not independently fitted normalization. λ_j and h_N positive in pinned convention, so no arbitrary phase. Source linearity and bounded fixed-profile low correlation matrices imply replacement of G∞ by moving G_N makes vanishing error as cutoff removed, since all difference coefficients tend to zero and low multilinears converge on common hierarchy. #953 scope §3 says products on original thirty fields coincide (even diagonals in that matched low prescription); no extension to independent higher source fits used here. Hence at separated f,g actual common physical M_± correlate as

    ω_d(M_±^phys(f) M_±^phys(g)) = lim_{N→∞} z_{N,d}² F_{±,N,d}(f,g;β_N) ≥ 0.

Then selected volume gives same nonnegativity. This step is stronger than only mod4 charge: the moving reference vector realizes exactly integer homogeneous microscopic chirality in centered slots, so finite-N topology selection and Pfaffian positivity apply. It does not supply strict continuum positivity; positive sequence may tend zero. Need ensure all quoted uniform tail and common selected sequence hypotheses hold; #949 allows neither independent bare current at moving N with measured links nor arbitrary other moving rows, but here the low finite-dimensional coefficient converges to fixed reference and physical unmeasured separated bilinear list so elementary multilinear convergence suffices.

## 2. Global SUSY Ward and chiral constancy on precisely selected low algebra

At the current main b62ef8e5... ledger F02 adjoint_overlap is canonically complete with specific complex compact radius-dependent time-filter class, selected interacting massless AP continuum e=0, H_F=H_M and enumerated dim≤4 local fields. Do not repeat older #882 concerns as if F02 unchanged. Pinned overlap_norm_charges_dec26.md (e6c74f97... evidence), Thm1 Eq(9), §§1–4: separately localized chiral Q_R and barQ_R have strong energy-graph limits on P_loc Ω, QΩ=Q*Ω=0 in global closed adjoint pair; actual finite-radius Hilbert adjoints need not converge and are not used. Norm charges §5 Thm4 extends same to almost every selected clustered sector. Generation 665ec816... Thm4(24)–(25) identifies local graded actions on V3, V7/2 and supersymmetry anticommutator a∂ on enumerated fields; Thm3(b) gives real-analytic separated correlations. #953 Normalization Thm Eq(1) and scope §3 compare resulting singleton vectors on old thirty-field algebra, fix common current factor a=1 in new convention, and do not require general dimension-four comparison. Thus global Ward on precisely matched bilinears is available under pinned selected e=0 hypotheses, not full arbitrary source hierarchy nor all couplings. Norm charge operator strong convergence of independently localized chiral families suffices; no product limit of actual finite-radius adjoints needed.

Algebra Thm1 identification φ=M_+^phys, barφ=M_-^phys (cf. witness Eq16 and leading free one-dimensional chiral kernels): bar q φ=0, q barφ=0, {q,bar q} φ=a∂φ. For separated profiles define odd A=(q_αφ)(x) φ(y) on common invariant local domain. Global vacuum Q,Q* annihilate and [Q,A} local, so ω([bar Q_dot,A})=0; derivative on second factor vanishes by chirality, first gives a∂_{x,αdot}ω(φ(x)φ(y))=0. All four invertible spinor coordinate matrices, then same derivative in y. Real-analytic separated functions on connected Euclidean configuration space x≠y therefore constant C_+. Same for negative chirality C_-. Equivalently smeared distribution derivative vanishes off diagonal; no pointwise contact claim. Combining §1 positivity gives

    C_±≥0,  ω∞(M_±(f)M_±(g))=C_± ∫f ∫g

for nonnegative separated profiles (and by multilinearity arbitrary separated profiles), with matched phase fixed by mass mark. The theorem says nothing about contact terms on diagonal. No assumption of globally well-defined supercharge on finite AP torus (it has no constant spinor), only selected four-space e=0 sector. If using different hierarchy or unproved vacuum invariance, conditional weak Ward lemma below is an alternative, not necessary for this established low sector. Neither nonnull chiral local operator nor exact Ward forces C>0: positive-energy chiral vectors can be Q-exact in Hilbert complex despite nontrivial local cohomology, and have zero vacuum overlap.

## 3. Clustered sectors, discrete chiral symmetry, and diagnostic interpretation

Pinned overlap_clustered_sectors_dec25.md Thm1(8): extreme sectors cluster in the mean over four-dimensional boxes; Thm2 decomposes ω∞=∫ω_λ dμ; Thm3(10) gives b_λ=ω_λ(B_+) (per unit profile), B_- expectation ζ conjugate b, γ sends b→−b, and any positive measure nonzero b implies ≥2 inequivalent sectors. Theorem3 states explicitly that mean |b|² (neutral reflected bilinear average) unknown whether zero. For precisely chiral linear combo M_+=φ the same result follows by linearity and reflection relation with inherited phase; Norm charges Thm4 gives a.e. sector vacuum Ward, so same-chiral pair is constant C_{+,λ}, mean clustering implies C_{+,λ}=b_λ² for b_λ=ω_λ(φ) in that chiral normalization. Thus C_+=∫b_λ² dμ. Finite AP state is invariant under Z4 (charge two operator flips sign): ω∞(φ)=∫b_λ=0; this is compatible with C_+>0 in a mixture of broken vacua. If C_+>0 then ∫|b_λ|²≥|∫b_λ²|>0, so at least two chiral-related sectors. Conversely C_+=0 doesn't force b_λ=0 a.e., phase cancellations possible unless prove extra phase/CP restriction; Z4 only relates ± and does not select exactly two vacua or universal phase. Translation/mean clustering in each sector is not automatically pointwise spatial cluster for selected invariant mixture; do not assume global pure vacuum. Neutral average reads ∫|b_λ|² independently and may be more powerful if same-chiral phases cancel. No spontaneous-breaking conclusion yet from finite N positivity only.

## 4. Exact positive mass response and susceptibility diagnostic

At each finite N define T_{±,N,d}=[m²] Z_{ν=±4}(m)/Z_0(0) as root note, nonnegative strict. The uniform mass variation D_m=mI+(1−m)D restricts to I on zero kernel, so its leading sector coefficient equals the two same-chirality additive marks at order2 (contact corrections of lower fermion degree cannot saturate). For real physical source parameter m_R use m_N=z_{N,d} m_R (actual calibrated scalar mark relation; higher-order mass prescription irrelevant to leading charged coefficient). Positive massive bridge supports all sectors. With n=ν/4 ∈ Z,

    χ_{N,d}(m_R)=<n²>_{m_N},
    [m_R²]χ_{N,d}=z_{N,d}² (T_{+,N,d}+T_{-,N,d}).

Proof: n=0 gives zero numerator, |n|=1 first factor m_N², |n|≥2 minimum m_N^4, denominator leading Z0. CP if proved relates ±; separate θ harmonics or chiral mass sources to isolate each. Independent centered pure-chiral generating source has index selection and even mark powers: Z_+(t)/Z0=1+ z² t² T_+ + higher even charged sectors (possible finite-order/source normalization choices explicit). Uniform analytic convergence of massive renormalized family incl index weighting would permit derivative interchange with cutoff, yielding physical topological susceptibility coefficient; #851 finite-order source integrability/zero-mode saturation does not by itself prove that global massive observable (nor index insertion locality). More direct use same-chiral low marks already in common source list, avoid index operator through sector identity. Strict limit requires positive bound, not merely finite-N coefficients.

## 5. Positive saturated pair measure and non-concentration

On fixed N,d use probability μ_sat over index4 exact-minimal kernel configurations, density w e^-βW [m²]Pf divided by its integral. For quaternionic dim2 kernel K, A=P_K M_f|K, B=P_K M_g|K, root exact Moore determinant mixed coefficient:

    F_N(f,g)/T_{+,N} = E_sat[Tr_H A Tr_H B − Tr_H(AB)].

This defines positive symmetric discrete measure Π_N(x,y) using A_x=P_K E_x|K for site projection. Let a_x=Tr_H A_x≥0, sum_x a_x=2. Then coefficient D_xy=Tr A_x Tr A_y−Tr(A_x A_y)≥0 and ≤a_x a_y (product trace real nonnegative), sum_xy D_xy=4−2=2. For g=1 ratio E_sat Tr A=2 mean f by translation invariance of μ_sat and covariant lattice translation of projections (AP wrap signs unitary); both marginals uniform. Consequently at fixed physical box, normalized Π_N has weak subsequential limits, but can concentrate entirely on diagonal despite uniform marginals. Uniform positivity at every finite N on any separated support still allows offdiagonal mass→0.

Sufficient no-diagonal lower transfer gate: define inverse participation density

    IPR_N=a_lattice^{-4} Σ_x a_x².

For δ>0, discrete pair bound and translation Cauchy gives

    Σ_{dist(x,y)<δ} D_xy ≤ Σ_{|z|<δ} Σ_x a_x a_{x+z}
       ≤ C(δ+a)^4 IPR_N.

If IPR_N is tight under μ_sat uniformly in cutoff (L¹ bounded stronger), truncate event IPR≤M and use total pair mass2 on complement; then Π_N neighborhood of diagonal vanishes uniformly as δ→0 and a→0. A sufficient analytic condition is tight covariant physical H¹ energy of normalized kernel zero modes in μ_sat: discrete Kato | |v(x+a)|−|v(x)| |≤|T_μ v−v| and 4D discrete Sobolev imply ||v||_{L⁴}²≤C(1+Σ||a^{-1}(T−1)v||²), hence density L²/IPR bound on finite-dimensional kernel. Root smooth BPST exact-edge no-pollution argument gives this physical H¹ for that fixed smooth family, not uniformly under charged μ_sat. General collar gives E≲a^-2 sup defect via Wilson-gap bound, which diverges. This is an operational projected-zero-mode localization target; no naive use of smooth saddle uniformity for interacting sector.

The second independent condition is strict normalized total z² T (or relevant local intensity), not implied by fixed-N Laplace. At fixed physical volume a positive limit z²T plus offdiagonal Π lower bound supplies some nonzero separated pair. But for four-space volume limit also need physical fixed-displacement weight.

## 6. Correct thermodynamic local intensity supplier

Let V_d physical torus volume, normalized Π_N of total2 translation invariant. Disintegrate into center and displacement: Π_N(dx,dy)=2/V_d dx μ_{N,d}(d(y−x)) (lattice counting equivalent), μ prob measure. Define relative displacement intensity

    ν_{N,d}=(2 z_{N,d}² T_{+,N,d}/V_d) μ_{N,d}.

Then renormalized marked pair is exactly
    z²F_N(f,g)= ∫ν_{N,d}(dz) ∫ f(x)g(x+z) dx
(with discrete physical a⁴ sums at cutoff). Positive measures; physical supports fixed. A sufficient strict supplier for C_+>0 is positive uniform liminf of ν_{N,d} on a fixed compact relative displacement annulus A⊂R⁴ separated from zero, in cutoff-first then selected volume order, with test f,g nonnegative disjoint whose convolution positive on a positive-mass subset (finite cover/pigeonhole yields one such pair). Smooth compact displacement tests avoid boundary convergence issues. If actual C_+>0 in §2, ν→C_+ dz distributionally on away-origin fixed compacts (since product tests span local displacement readouts by approximation); no claim near diagonal. This is the precise scale-preserving target. Global integrated susceptibility may grow like V², yet relative measure could drift to displacement ~d or concentrate at zero, so global T or IPR alone cannot certify fixed separation at infinite volume. Conversely a uniform local positive marked pair is exactly what is needed; no necessity to control entire ν globally.

Existing #851, #949, #953 furnish source convergence/saturation and low normalization; they do not provide positive comparison between charged topological high-mode integrations and neutral vacuum denominator. Nonnegative measures allow monotone lower bounds but no uniform strictly positive comparison merely from open saddle. At actual β_N∼(3/π²)log(1/a_N), a fixed charge-one bare BPST action W≈2π² yields e^{-β W}∼a^6 in SU2, while arbitrarily small Haar neighborhoods can have volume exp(-cN⁴) and Pfaffian determinant ratios uncontrolled. Semiclassical continuum expectation requires compensating fluctuation/RG scale factor (ρ/a)^6 (b0=6) and physical mass-zero-mode factors (m_Rρ)^2 instead of bare m_N²; neither follows from vacuum running alone. Need RG sectorwise comparison of normalized positive saturated density, relative effective action/determinant around smooth topological coarse backgrounds, and zero-mode profile transport, or another exact lower witness. One practical sufficient theorem: at fixed physical block scale, an open coarse charge-one set with positive limiting saturated intensity and uniform local profile lower bound after integrating high histories; normalizing by same physical vacuum denominator. No claim existing packets prove it. Do not confuse positivity of massive support with lower bound as mass→0 and cutoff removed.

## 7. Optional weak vacuum Ward lemma (not needed where F02 applies)

If a future sector only has spatial charge density bound R^-3||Q_RΩ||²→0 for both chiral adjoint-related charges, without strong global Q convergence, one can still prove weak local vacuum Ward under graded locality and exact plateau commutator. For odd local smeared A, spatial average A_R=R^-3∫ψ(x/R)α_x(A) dx within charge plateau. Graded locality makes anticommutator of odd translates vanish beyond fixed spatial separation for compact time supports; near-pair measure O(R³), Cauchy fixed-energy domain gives ||A_RΩ||² and adjoint version ≤C R^-3. Then ω({Q_R,A_R})=ω(δ_Q A)∫ψ, bounded by charge norm times average vector norm→0. This does not prove Q_RΩ→0 or global operator. Euclidean heat-damped norm density alone not sharp-time norm: can choose fixed Schwartz real-time smear with rapid energy damping dominated by e^-tH on positive spectrum, e.g. Gaussian or compact frequency smooth function; time tails controlled by temperateness and plateau locality as |t|≥cR, but exact local commutator approximation must be checked. On the actual selected e=0 low algebra F02 strong independently localized chiral limits already yield the required global Ward, so no new lemma necessary here.

## 8. Conclusions and next action

Rigorous consequence conditional on common selected low supplier: continuum same-chiral separated pair is a nonnegative constant, exact topological integer selection preserved by moving pure-source G_N calibration and supersymmetry constancy from completed F02 plus #953. Strict positivity remains unproved. If achieved, it establishes a charged nonperturbative condensate diagnostic and ≥2 chiral-related clustered sectors in selected invariant mixture, not correction to neutral κ. The most direct current target is positive lower limiting relative-displacement intensity for one fixed annulus, or equivalently a positive uniform low marked-pair bound on common RG path. Auxiliary diagnostics are mass-curvature/topological χ derivative and zero-mode IPR tightness. No grade or repo write.

Source-order phase caution: #949 unweighted X are centered field-order slots; occupied Words convention may multiply an even k-word by i^k (single bilinear k=2 minus, product k=4 plus). Root saturation proof §4 uses explicitly positively signed quadratic λ^T C M_f P_ελ/2 derivatives and raw=centered on index-four because lower degrees vanish. When identifying one-point field phase, retain pinned common source convention, not an arbitrary i rephase. Any shared real minus per bilinear leaves same-chiral pair unchanged; four-slot phase i⁴=+1. The positive z_N formula is the magnitude from scalar transport, with field-order signs handled exactly once. Thus nonnegativity of the pair does not silently assume a chosen condensate phase for b_λ.

## 9. Genuine beyond-all-orders *continuum* short-distance rate if C_+>0

Running witness Eq(19) in the same old chiral normalization gives neutral separated scaled test F_r(x,y)=F((x-z)/r,(y-z)/r), disjoint supports, nonnegative nonzero F, I(F)=∫F/|x-y|^6>0:

    ω∞(M_+ M_-;F_r)∼𝔟 I(F) r²/[log(1/r)]², 𝔟>0.

Phase of opposite-charge reader can be fixed by reflection; use absolute value if needed. The exact separated chiral constancy proved above gives ω∞(M_+ M_+;F_r)=C_+ r⁸∫F. Thus if C_+>0,

    R_+(r)=ω∞(M_+ M_+;F_r)/|ω∞(M_+ M_-;F_r)|
        ∼ [C_+∫F/(𝔟 I(F))] r⁶ [log(1/r)]².

Both numerator and denominator use same chiral scalar field wave normalization (reflection-related magnitude); finite multiplicative source rescaling cancels in magnitude. In declared calibrated physical weak coupling g_R²(r) with g_R²(r) log(1/r)→4π²/3 for pure SU2, it follows by taking logs that

    lim_{r→0} g_R²(r) log R_+(r) = −8π²,
    R_+(r) = O(g_R^{2M}) for every fixed M.

This is a genuinely nonzero beyond-all-orders continuum short-distance diagnostic **conditional on strict C_+**: pure microscopic integer-chiral source prescription has identically zero ordinary perturbative same-chiral coefficient in index-zero sector, not a finite-order comparison. Wave factors/log corrections affect prefactor, not leading logarithmic rate. No Borel resummation subtraction needed for this charged observable with all perturbative coefficients zero. The logarithmic rate equals charge-one instanton action in canonical coupling, but does not prove single-instanton dominance or semiclassical determinant coefficient. It is not the fixed-N β-first Laplace theorem and not a neutral κ effect. If C_+=0 physical R_+ identically zero off diagonal and no claim of such rate. This sharp potential result derives directly from existing neutral running and global chiral Ward, so one missing positive local-intensity supplier would make it rigorous on selected continuum.
