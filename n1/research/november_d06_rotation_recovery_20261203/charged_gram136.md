# R136 — actual static-adjoint trace bridge and a paid descending-energy cutoff of the full diagonal Gram

D06 Issue #300 / evidence PR #303 (distinct), original Wilson–Majorana, human operator Renko6626, native Dot Astra author lane r136_low_gram, separate analytical AI review requested. Input 9e9a68c09017466df830cd429c9c6beaa46c35ad; frozen D06 acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Same original all-AP transfer, signed normalization and strict inner mass subpole, cofinal even N with the admitted R74 tiling √β≤L_0≤2√β and N/L_0 even, β=4 log N, κ→1/8. No Codex, route, G, score, owner or D10 change.

**New actual gain.** The R135 complete two-placement negative Gram admits an internal spectral cutoff removing every charged or neutral intermediate with transfer eigenvalue significantly *above* the external one (energy below it). On the whole surviving R127 low external band (0<h\le H_{\rm ext}), choose the cutoff within (H_{\rm ext}+C_p\log N/N+1/N) in internal log-energy. The error is arbitrarily small polynomial in N in the real R127 σ-weighted thermal norm (and finite-cut negativity remains). The missing ingredient, rather than an unjustified charged Gibbs swap, is an exact bounded character mark at the retained temporal holonomy. The genuine R74 once-read long-loop contraction then gives **O(exp(−cβ²))** upper bounds for the unnormalized static-adjoint thermal trace and its fixed local Wilson electric-spin moments (up to polynomial β) divided by the *original physical* partition. For charged terms in the fixed-P low h~W band the retained cutoff transfer eigenvalue can therefore be moved below the external eigenvalue by a logarithmic cβ²/N, i.e. to higher intermediate energy; for neutral Haar-trace terms keep the original positive H cutoff. The full source cutoff is proved via geometric spectral bins and a fourth-moment Hilbert–Schmidt bound, without a dimensional penalty or a naked inverse transfer. Upward internal energy transitions are not removed and genuine external low-band off-diagonal smallness remains to be established.

## 1. The charged trace with the actual temporal holonomy and one-cut spin mark

Immutable inputs: native all_slab_majorana_transfer.md e43f6139774cd87ca54f764fa8f9705667c8726c (4),(9),(11),(13),(14), source_transfer_theorem.md 75324f1cb1179284b54652d2eb2dc8f16e2087a5 §5 (19)–(24); R74 haar_ball_wilson_graphs.md be4e1b97b58210697fd03a5f1034b26dd486e17d §§1–4 Eq.(1); R78 compressed_gibbs_heatbath.md 69cec95f49d52927e6a12e564e7cd27e2de68d43 §§1–2 signed TV; R89 axial_transfer_dyadic_decay.md 96e4ef7fe389879ec7360f227d3af72d4ff88517 §§1–2; R97 original_electric_spin_exponential_moments.md e51c0833e60f793290b59e3047ee3a8de7168916 all sections; R113 electric_fsum_lead113.md 1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b §§2–3; R117 flip117.md 2f262908c32852321d5754cd941755124641bc73 (6),(8); R127 ward127.md b2632951aa62365ef79267b0f9095ae3464ac8be (1),(2),(6); historical E14 covariant_translation_stress_dec09.md c0622959cf28b586e86b71bf18abdea4ca146998 at 20c81a7a584bd7bbb7f075150311114b44cb6b7f (29),(30); R135 physical_tangent135.md 5ce06f93e14920da28523e5bf823a72d3ac6d4fa §§1,2,5,6, and physical_tangent_review135.md 0d4c02e6b0c9106f4df13688324765ca8982f3e8. As there C=vFκ=JJ*, k=K^(1/2), Y=J*k, X=Y*Y, T=YY*, Z=Tr_phys X^N=Tr_phys T^N. All unprojected operators act on the full gauge/Fock space first. X,T positive compact injective with smooth eigenvectors at fixed cutoff; matching by Y/√λ preserves gauge representation and parity.

Let the time-independent local gauge group be $\mathcal G=SU(2)^{V_s}$, with unitary action $G(g)$ simultaneously on stored links and on the actual adjoint Fock space. Fix a site x and integer or half-integer SU(2) irrep ρ of fixed dimension d. Define $\Pi_{x,\rho}$ as projection onto the isotypic representation ρ at x and trivial at every other site. It is the full isotypic projector, not a projection onto one color component:

    Π_(x,ρ) = ∫_(G^Vs) d overline(χ_ρ(g_x)) G(g) dg.               (1)

Schur orthogonality on each nonzero finite-dimensional spectral eigenspace proves (1), with the trivial character projectors on all other sites. For trivial ρ it is Π_phys. All these commute X,T and the central spin multipliers. On the actual Wilson trace, temporal gauge fixing leaves one seam holonomy g_y at each site y: source_transfer_theorem.md (21) uses the unweighted integral in (1). Retaining its integrand, the same coherent kernel multiplication gives, for the normalized original signed gauge law ω,

    Tr(Π_(x,ρ) X^N)/Z = ω[d overline(χ_ρ(H_x))],                   (2)

where H_x is the product of original time-directed gauge links around the x temporal circle, changed by conjugation under any gauge change. The holonomy may be inverted by the seam convention, but SU(2) characters are real and invariant under inversion. This mark is gauge invariant and bounded by d². It affects neither the original AP fermion minus sign nor its actual adjoint holonomy transport. In particular the trace on the left is nonnegative, even though the integrand of the right is signed; by actual R78 `||ω||_TV≤1+sp`, it is ≤d²(1+sp). The resulting charged moment functional is **not normalized by its own partition**, which could be zero or tiny. The reference remains Z. We need only the neutral and one-site adjoint (d=3) sectors below. No positivity of an independently projected charged gauge measure is used.

We also need unbounded spin multipliers, for which (2) alone is insufficient. For any fixed stored spatial link e, use the R97 actual character-averaged electric convolution: (k_s(U)=\int_{SU(2)} k_0(g h_s g^{-1}U)dg), (k_0(U)=\exp(\beta\operatorname{Tr}_f U/2)), (h_s=\operatorname{diag}(e^{s/2},e^{-s/2})). Its positive electric multiplier is (M_j(s)=(2j+1)^{-1}\sum_{m=-j}^{j}e^{sm}); the actual full comparison ratio on all U is (|k_s(U)/k_0(U)|\le\exp[\beta(\cosh(s/2)-1)]). Fixed scalar kernel normalization cancels from the ratio. This is the entire analytic evaluation/Schur averaging of the original kernel, not a contour shift. Because M commutes k and G, the trace with the character projector and the spin multiplier at one cut is

    Tr(Π_(x,ρ) X^N M_(j_e)(s))/Z
      = ω[d overline(χ_ρ(H_x)) k_s(U_(τ,e))/k_0(U_(τ,e))]
      ≤ d²(1+sp) exp[β(cosh(s/2)-1)].                           (3)

An insertion at the seam is included by exactly the same fixed twist on the central modified kernel; alternatively cyclically choose any one cut. This does not remove or duplicate the character mark. As in R97, first truncate the positive multiplied character coefficients to spins ≤L; the bounded diagonal operators commute $\Pi_{x,\rho}$, and the trace (\operatorname{Tr}(\Pi X^N M^{\le L})) increases. The modified kernels converge uniformly at each finite cutoff by the absolutely summed entire Wilson series at fixed s. Haar integration in the holonomy with the bounded character and all other fixed-cutoff coherent factors therefore converges; the original one-link kernel has positive minimum, giving the stated exact full ratio. This verifies (3) for the unbounded M without applying TV directly to a spin operator on Hilbert space. Nonnegativity is operator-side, not a pointwise claim about k_s. The same joint fixed-link extension with several cut multipliers is available but not needed.

At (s=\beta^{-1/2}), the RHS is uniformly O(d²). R97's (M_j(s)\ge\frac14 e^{sj/2}), also for half-integer j, now implies every fixed charged local Casimir moment

    ν_(X,ρ)( (1+j_e)^m ) :=
         Z^-1 Tr(Π_(x,ρ) X^N (1+j_e)^m)
         ≤ C_m d² β^(m/2).                                     (4)

This follows from ((1+j)^m\le C_m \beta^{m/2}e^{j/(2\sqrtβ)}) for β≥1. Bounds uniform in e,x including overlaps and AP seams, because (3) used independent bounded holonomy factor and actual R97 pointwise ratio. We never restrict the original physical external denominator, equate charged source laws, or condition on rare large spin under a fictitious probability.


### 1a. Actual static-adjoint mass is exponentially small, also with the electric moment mark

R74 haar_ball_wilson_graphs.md (1) states the true original signed law contraction for any fixed nontrivial SU(2) irrep ρ on a path reading J selected stored links once, with their endpoint sets at least $\ell=\lceil\beta^3\rceil$ apart in the periodic fine metric, and any bounded scalar spectator not reading the selected links. The bound on a normalized character is

    |ω[J_ext χ_ρ(H)/d]| ≤ C_ρ ||J_ext||∞ [exp(−c_ρ J/β²)+exp(−c'β²)].

Its proof assumes the same admitted R74 tiling √β≤L_0≤2√β with N/L_0 even (not every even N automatically), and does not demand contractibility or restrict the seam; the native Pfaffian gap-safe product balls use the actual periodic metric and all hopping signs. Apply it directly to the temporal winding at the fixed spatial site x, consisting of exactly N distinct positive temporal links. Select every $\ell+2$nd link along that circle, starting at time zero and stopping after $\lfloor N/(\ell+2)\rfloor$ choices. Periodic spacing including the last-to-first gap is at least $\ell+2$, hence endpoint separation ≥ℓ. The path reads each once. For the electric M_j(s) mark of (3), choose the spectator $k_s(U_{\tau,e})/k_0(U_{\tau,e})$. It reads only the four original plaquette links of one time-spatial cut, including at most two selected temporal links: omit these from the selected set, with J still ≥c N/β³ for large N. It has sup norm ≤exp[β(cosh(s/2)−1)], uniformly O(1) at s=β^-1/2. For the trace without the electric mark take spectator 1. Both are bounded original *gauge-only* observables after the actual spin-character kernel modification justified in (3); no unbounded-spin TV application. Thus for any fixed nontrivial ρ,

    0≤Tr(Π_(x,ρ) X^N)/Z ≤ C exp(−c0 β²),
    0≤Tr(Π_(x,ρ) X^N M_(j_e)(β^-1/2))/Z ≤ C exp(−c0 β²).       (4a)

The first exp(−c_ρ N/β⁵) term is ≤exp(−c0 β²) cofinally since N exponential in β, and the fixed d² projector-mark factor is harmless. Using (4) pointwise spin domination by M then gives $ν_{X,ρ}((1+j_e)^m)\le C_m β^{m/2}\exp(-c0 β²)$ for each fixed m. Constants uniform in x,e and in the admitted mass/seam calendar. Trivial ρ has only the earlier polynomial bound; do not apply the nontrivial contraction to its unit character. The severe suppression refers to the bare static charge sector at a single site. A long bare Polyakov loop can have a divergent perimeter renormalization, so this is **not** a proof of confinement, an area law, a spectral gap of renormalized physical charges, the physical neutral hierarchy, or a bare lattice gluino propagator bound.


## 2. Charged relative moments and actual intermediary representations

Extend the R113 §3 site relative Casimir comparison using the same trace (
u_{X,\rho}) (4). R_e=the positive central one-link Casimir, and the gauge-equivariant J,Y preserve each chosen isotypic space. For each full matched eigenpair η_i=Yψ_i/√λ_i in that space, R113's exact differential relation (D(Yψ)=Y Dψ+G_e^*Yψ) is unchanged on the full smooth core. R113 proves for each fixed k, after absorbing lower polynomial differential terms using spin interpolation,

    ||R_e^k η_i|| ≤ 2 ||Y R_e^k ψ_i||/√λ_i + poly_k(β).

It depends only on the bounded fixed-order local relative coefficients of J and their derivatives, not on invariant external ψ. The crucial AM–GM line applies to (R_e^k), which commutes every gauge action and is selfadjoint on the same isotypic space:

    Z^-1 Σ_(i in ρ) λ_i^(N−1)||Y R_e^k ψ_i||²
    = Z^-1 Σ_(i,j in ρ) λ_i^(N−1) λ_j |(R_e^k)_(ji)|²
    ≤ Z^-1 Σ_(i,j in ρ) [(N−1)/N λ_i^N+λ_j^N/N] |(R_e^k)_(ji)|²
    = ν_(X,ρ)(R_e^(2k)).

The fixed additive polyβ in the vector inequality after squaring costs (\operatorname{Tr}(\Pi_\rho X^N)/Z\le C d²) from (2), or from (4a) with its exponential smallness for nontrivial ρ. Hence (
u_{T,\rho}(R_e^{2k})\le \operatorname{poly}_k(\beta)) uniformly also in the one-site adjoint sector, and indeed ≤polyβ exp(−c0 β²) there by (4a) (both Casimir term and additive zeroth mass carry this suppression). This does not make a trace swap on a single colored generator.

For an anchor x and each component generator used in R135 (19), the actual P=D^L_(x,i)+D^R_(x−i,i) transforms as the adjoint at x and is invariant at other sites. That follows by conjugating left/right angular derivatives under the site gauge action: their color generators are transported by Ad(g_x), independent of the opposite endpoint. Applying P to a neutral external vector gives a vector in (Π_{x,adj}), or zero: the map from the three-dimensional adjoint roster to the Hilbert space intertwines representations. The relative site (O=a_P^*=J^*P^* J^{-*}) for the skew P convention is the R135 (a_P^*=-P+G^*) (since (a_P=J^{-1} P J=P+G)). Gauge equivariance of J gives the same adjoint transformation for (a_P^*). Each densely defined first-order derivative on the full smooth core is closable because its formal adjoint is defined on the same dense core; no characterization of the full closed domain is needed. Adjoints on smooth vectors have the displayed differential form. Every fixed (OO^*) term is a second-order angular word with bounded polyβ local multiplier coefficients, by R113 §2. Two derivatives on one link cost (|R_e η\|); for distinct links (D_e,D_f) commute and (|D_eD_fη\|²\le C\langle η,R_e R_f η\rangle\le(C/2)(\|R_eη\|²+\|R_fη\|²)). Differential words need not individually remain charged; this is a bound on their full output norms, using invariant Casimirs on the input. Combined with (4a) and the site comparison, this gives

    Σ_(m in adj at x) λ_m^N/Z ||(OO*) χ_m||² ≤ polyβ exp(−c0 β²).  (5)

for O=P on X or O=a_P^* on T, where χ_m is the actual full charged eigenvector at the indicated placement. It is a charged-weighted *upper* bound normalized physically, not an assertion of a charged gap.

The remaining complete R135 positive Gram components have the corresponding upper bound as well (adjoint exponential suppression, or neutral polynomial bound):
- Magnetic density (-M_x=\fracβ8\sum_{i<j,a}|F_{ij}^a(x)|²): use the actual bounded colored multiplication (O=F_{ij}^a) on T (the clover at its single anchor transforms adjoint). Its norm is bounded uniformly, and β is an outside coefficient.
- Exact full relative flip (h_{\Phi,x}=\sum_{b=c_k,c_k^\dagger\,\text{at }x} U_b U_b^*), (U_b=J^{-1}bJ) (R117 (6)): use (O=U_b^*) on T. This is a linear adjoint Majorana-color roster at x; no projection onto a single Fock number is made. It takes either parity into the opposite parity, but the ordinary original charged trace in (2) includes both parities. R117 (8) gives each (U_b,U_b^*) uniformly bounded in full Fock norm via the actual (B^{\pm1/2}) matrices and fixed κ strip; no uniform full J inverse needed.
- Haar/raw trace density b_e on X: use (O=b_e^{1/2}) which is gauge invariant and preserves the neutral sector. Its squared norm as (OO^*) costs (
u_X(b_e^2)\le\operatorname{poly}\beta); the actual Bessel ratio (0\le b_e=2j/β+I_{2j+2}/I_{2j+1}\le2j/β+1) from R115 `electric_candidate115.md` 7fdc2384262321fa4505acdc919eee24a08baf0c applies without any alternative scalar normalization. The spatial averaging (ar f_e=(f_x+f_{x+i})/2) is retained.

Thus any fixed local member of the actual R135 **complete** negative Gram has a uniform bound in the appropriate sector: take (5) with factor $e^{-c0 β²}$ for charged electric, magnetic and full flip terms, and omit this factor for neutral raw trace. This is an upper bound only. Scalar coefficients β, β^-1, r^-1 occur in the true complete source combination; all cost at most polyβ. Neither the existence nor the positivity of a charged Hilbert intermediate replaces the original Gauss restriction on the external spectrum.

## 3. A geometric bin estimate: remove descending energy without dimension or inverse transfer

We prove the needed actual per-anchor bound explicitly. Work at one placement with L=X or T and physical eigenvectors ψ_i or η_i, called ζ_i. Let (λ_*) be the top eigenvalue of L on the **full** space (finite positive by compactness). Use bins (I_b:\ r_b e^{-1/N}<\lambda_i\le r_b), (r_b=\lambda_* e^{-b/N}), (b=0,1,\ldots). Each bin has finitely many actual physical eigenvectors. Define (Π_b^+) to be the spectral projector in the appropriate charged (or invariant neutral) intermediate sector onto eigenvalues (\lambda_m>e^H r_b). These projectors are finite rank, increasing with b. Their complement (Q_b=I-\Pi_b^+) is taken on this intermediate sector. Put

    v_i=O ζ_i,       v_i^H=Q_(b(i)) v_i.

For a strict pair λ_i>λ_j, b(i)≤b(j), and hence (Q_{b(i)}Q_{b(j)}=Q_{b(j)}). The exact Gram error is

    E_(ji) := <v_j,v_i>−<v_j^H,v_i^H>
             = <ζ_j, O* Π_(b(j))^+ O ζ_i>.                         (6)

In particular v_i^H is defined independently of the external test profile and of j, still a full charged vector with its original transfer, and the finite-cut Gram remains positive. Since (\lambda_m\le e^H r_{b(i)}\le e^{H+1/N}\lambda_i) for every retained eigenvalue, the removed portion bounds precisely downward transfer energy (larger λ); it includes every (λ_m>e^{H+1/N}\lambda_i), and excludes (λ_m\le e^H\lambda_i). This is a one-sided cutoff, not a physical energy gap.

For any b, (A_b=O^*\Pi_b^+ O) has an unambiguous bounded finite-rank extension: (A_b=\sum_{m\in\Pi_b^+}|O^*χ_m\rangle\langle O^*χ_m|) on the physical input space, or the full space if desired. Every charged eigenvector is smooth; (OO^*χ_m) is well-defined there. On full Hilbert space,

    ||A_b||_HS²
       = Σ_(m,n in Π_b^+) |<O*χ_m,O*χ_n>|²
       = Σ_(m,n in Π_b^+) |<χ_m,OO*χ_n>|²
       ≤ Σ_(n in Π_b^+) ||OO*χ_n||².                              (7)

The upper bound is Bessel in the actual full intermediate space, not a factor counting states, and restriction to physical inputs/outputs can only decrease the HS norm.

For each external physical i, (p_i=\lambda_i^N/Z). Using (7), summing bins and exchanging nonnegative sums, we get

    Σ_i p_i ||A_(b(i)) ζ_i||²
       ≤ Z^-1 Σ_b r_b^N ||A_b||_HS²
       ≤ Z^-1 Σ_m ||OO*χ_m||² Σ_(b:λ_m>e^H r_b) r_b^N
       ≤ (1−e^-1)^-1 e^(-NH) Σ_m λ_m^N/Z ||OO*χ_m||²
       ≤ polyβ e^(-NH).                                          (8)

Indeed once (r_b<e^{-H}\lambda_m) the following (r_b^N) form a geometric series of ratio (e^{-1}), whose first term is ≤(e^{-NH}\lambda_m^N). Empty bins pose no issue. No inverse λ appears and the possibly tiny unnormalized charged partition is never divided out.

In strict (0<h=\log(\lambda_i/\lambda_j)\le H_{\rm ext}) one has (p_i\le e^{N H_{\rm ext}} p_j). Since (A_b) is selfadjoint, Bessel over the *physical* i and (8) prove the actual per-anchor squared entry cost

    Σ_(strict phys i,j:0<h≤H_ext) p_i |E_(ji)|²
        ≤ exp(N H_ext) Σ_j p_j ||A_(b(j)) ζ_j||²
        ≤ polyβ exp(−N(H−H_ext)).                                 (9)

Every replacement and its error are independent of the real Fourier profile f. Apply full spatial normalized Parseval to each fixed anchor roster and finite Cauchy–Schwarz over its components and placements. The R127 actual Hτ* profile multiplier is bounded and its soft set is a subset of the full real Fourier roster. For edge terms use the original bounded spatial averages. Thus (9) holds, up to fixed polyβ coefficients, for the integrated squared difference of the original R135 two-placement complete (B_f^{2G}) and its cutoff (B_f^{2G,H}). The latter remains negative semidefinite as a matrix on every finite external spectral cut for f≥0 uncentered, because the exact Gram family of vectors v_i^H is used for each constituent; this is not asserted for signed Fourier profiles or after subtracting the mean.

On the actual R127 bounded band (0<h\le\min(H_{\rm ext},H_0)), the strict positive reference (d\mu) has coefficient (p_i(1-q^N)(1+q)/(1-q)\le C_{H_0}p_i/h), (q=e^{-h}); (σ=\sinh h\le C_{H_0}h), and (K_W\le C). Therefore multiplying the squared entry cost (9) by the physical weight proves

    ∫_soft ∫_(0<h≤min(H_ext,H0)) K_W σ²
                          |B_f^{2G}−B_f^{2G,H}|² dμ
       ≤ C_H0 polyβ exp(−N(H−H_ext)).                            (10)

Use (H=H_{\rm ext}+A\log N/N) for any required fixed positive A. This buys N^-A up to polyβ without a spatial-volume factor, a charged normalization substitution, or replacing the original source contact. By the bounded scalar log ratio and previous R135 W⁵ error, (10) allows the complete diagonal on the R127 surviving interval to be replaced by this cutoff Gram (choose A>fixed power needed for W²B0 and W≥c/N). For charged terms the stronger estimate (8) carries the factor exp(−c0 β²) from (5), unchanged through (9),(10). The bin construction and series are valid for any real H including negative (strictly positive thresholds e^H r_b). Hence choose $H_{adj}=H_{ext}-c_0\beta²/(2N)$, giving exp(−c0 β²/2) squared error, which is superpolynomial. The remaining charged intermediate eigenvalues satisfy $\log(\lambda_m/\lambda_i)\le H_{adj}+1/N$. At fixed P and h~W~1/N, H_ext=C W, so H_adj+1/N ≤−c0 β²/(4N) cofinally: **all** retained charged intermediates lie higher in energy than their respective neutral external state by at least c0 β²/(4N). Since a=P/N, the relative physical energy of this retained charged leg is at least c0 β²/(4P) for fixed P. This is a paid source spectral restriction, not an unconditional full charged spectral gap: it permits rare external pairs removed only in the original weighted source norm. On the full R127 active band, H_adj may be positive, so do not claim a sign of the remaining internal gap. Neutral Haar raw trace still uses positive $H_{n}=H_{ext}+A\log N/N$. Different thresholds by constituent preserve positivity of their sum. The full surviving upper bound is (H_{\rm ext}=\min(H_0,\sqrt{W³/B0})), (B0=W³+W N^{-\gamma}) with γ=.001695952274766236 from R130/R135. On h~W only it is enough to take (H_{\rm ext}=C W). On the cofinal physical clocks W=O(N^-1/2), H_ext→0. Thus only a narrow strip of descending internal energy can survive on the whole active external interval; the opposite direction (smaller λ, i.e. higher intermediate energy) is not suppressed by this argument.


## 4. An actual quarter-circle charged propagation of each Gram constituent is already negligible

There is another concrete consequence of (4a)–(5) that does not require the bin cutoff. Restrict to a single **charged** constituent O of the above electric midpoint/site, magnetic or complete relative flip Gram. Write \(L_n,L_c\) for the restriction of the *same* actual X or T to the physical neutral sector and the full one-site adjoint isotypic sector, respectively. Use the full smooth-core operators O and O* throughout. The restriction of O to physical neutral vectors maps to H_c; O* on H_c may have other output sectors. Restrict the whole product to neutral external outputs only *after* forming it; an insertion of a neutral projector inside OO* is neither needed nor silently made. In addition to (5) we have

    M_n := Z^-1 Σ_(i phys) λ_i^N ||O* O ζ_i||² ≤ polyβ,
    M_c := Z^-1 Σ_(m adj) λ_m^N ||O O* χ_m||² ≤ polyβ exp(−c0 β²).      (11)

For \(O=P\) or \(a_P^*\), the \(O^*O\) word is second-order with the same R113 local multiplier and Casimir norm bounds used in §2, now on the original physical external input; no charged-sector or neutral projection is inserted inside O*O or OO*. For magnetic F or relative linear CAR \(U_b^*\) both full coefficients have bounded norm. The physical and charged parity spaces include the full ordinary AP thermal roster; odd O maps parity to the opposite parity and all intermediate sums still use that actual full charged roster.

Define \(t=N/4\) and the true spectrally propagated source entries

    C^(t)_(ji) = (λ_i λ_j)^(-t/2) <O ζ_j, L_c^t O ζ_i>.             (12)

When t is an integer, the L_c^t factor is the literal t-step transfer through the indicated static charge sector at that placement. For N≡2 mod 4 the positive fractional spectral power is well-defined; we do not claim a literal noninteger lattice step. (12) is a diagnostic propagation of the actual source leg, not equality to the unpropagated local Grams at t=0; in particular it is not a substitute for original contacts or EOM identities.

The full weighted **input-oriented** version \(\lambda_i^{-t}\langle Oζ_j,L_c^tOζ_i\rangle\), without any external spectral restriction, has squared-pair sum bounded by

    Z^-1 Σ_i λ_i^(N−2t) ||O* L_c^t O ζ_i||²
       = Z^-1 || O* L_c^(N/4) O L_n^(N/4) ||_HS²
       ≤ Z^-1 ||O* L_c^(N/4)||_(S^4)^2 ||O L_n^(N/4)||_(S^4)^2
       ≤ sqrt(M_c M_n) ≤ polyβ exp(−c0 β²/2).                   (13)

Here Bessel over the physical outputs is bounded by the norm of the full O* output; the HS equality uses the full O* and actual neutral input with the oriented factors. Restricting final outputs to neutral can only decrease this whole HS norm. To justify the actual unbounded differential O in the Schatten Hölder step, first truncate the eigenbasis of L_c to a finite sum P_R. The operator \(O^* L_c^{N/4}P_R\) then has finite rank with smooth eigenvector inputs. Its full-output S4 norm to the fourth power is exactly

    Σ_(m,l in P_R) λ_m^(N/2) λ_l^(N/2)
                          |<O*χ_m,O*χ_l>|²
       ≤ Σ_(m in P_R) λ_m^N ||OO*χ_m||² ≤ Z M_c.                (14)

Indeed symmetry of the squared matrix elements and arithmetic-geometric mean of the two positive thermal factors give the first bound, followed by ordinary Bessel. The same bound for the tail between any two nested truncations proves convergence in S4, since the tail of the actual positive moment (11) tends to zero. Repeat with \(O L_n^{N/4}P_R\) using M_n. Their product therefore converges in HS norm by Schatten Hölder, proving (13) with no unbounded trace cycling and no charged denominator. For each smooth external vector ζ_i, the convergent matrix element agrees with (12): \(O L_n^{N/4}ζ_i=\lambda_i^{N/4}Oζ_i\), and for the first factor the output tested against a smooth external ζ_j equals \(\langle Oζ_j,L_c^{N/4}v\rangle\) for every v in the charged Hilbert space by bounded extension and convergence of the spectral sum. This proves the claimed identification without requiring \(L_c^t\) to map an arbitrary vector into a specified unbounded closed domain.

On \(0<h=\log(\lambda_i/\lambda_j)\le H_{\rm ext}\), the squared symmetric normalization in (12) differs from that input-oriented one by \(\exp(t h)\le\exp(N H_{\rm ext}/4)\). Thus

    Σ_(strict phys i,j:0<h≤H_ext) p_i |C^(N/4)_(ji)|²
       ≤ polyβ exp(−c0 β²/2 + N H_ext/4).                       (15)

This is superpolynomial if \(H_{\rm ext}\le c_0\beta²/N\), and in particular at fixed P for \(h\le C W\), W=Θ(1/N). It does not reach the entire upper active interval \(H' \sim W N^{\gamma/2}\) or the joint P~sqrt N band in general. The bound also applies to any fixed anchor roster of the above charged terms; normalized real spatial Parseval uses (12) defined independently of the test profile, so summing the actual soft set costs no volume factor. Since σ² dμ on bounded h is at most C h p_i, the same superpolynomial error holds in the genuine K_W-weighted σ-norm used in R127. We do not apply this suppression to the neutral Haar trace term.

Consequently the actual neutral low-energy matrix products via charged fields become negligible if their **charged leg is propagated** a quarter of the ordinary thermal circle, even for the true unbounded electric derivative mark. This complements the downward cutoff: the local instantaneous Gram is not claimed small, and it is invalid to replace it by the propagated version without paying their difference. The next source-specific task is to relate the actual instantaneous Gram to this propagated diagnostic by the genuinely estimated transfer differences, or control the retained higher-energy charged vectors' overlap directly. No such step has been established here.


**Scope.** The genuinely new charged temporal-character spin/moment bridge establishes superpolynomially small static-adjoint zeroth and fixed local spin moments under the original denominator, the actual quarter-circle propagated charged-source estimate, and the dimension-free cut removes descending intermediate transitions from the complete Gram (plus an actual higher-energy strip at fixed P for charged intermediates). This does not establish an external low spectral overlap estimate of the remaining vectors, even at p=0, or identify a conserved local total log Hamiltonian. A positive Gram can couple near physical energies through common *higher* energy charged modes; thresholding them all out would be incorrect. The original coincident-clock literal source contacts remain R114/R116/R117/R127, not products of truncated Grams. The original D06 full physical tuned mass, common finite-volume and infinite-space Spin(4) hierarchies, scalar H3, complete low-band angular price and D10 remain open. This is not a counterexample to D06, a separate regulator, new G or completed milestone.

## Verification

Finite exact tests and Lean declarations accompany this analytical proof. They check projector character normalization, finite geometric bin price with variable input, nested cutoff Gram intersection, exact finite HS bound and weighted thermal budget; not formalization of SU(2) path-integral gauge fixing or the unbounded-operator analytic argument. The actual source pin list is included in the Python replay. The author actual commands were

```
ROOT="$PWD"; cd lean-tools/audit
PATH="$ROOT/lean-tools/lean-4.36.0-linux/bin:$PATH" lake env lean -t0 -DwarningAsError=true "$ROOT/r136_research/ChargedGram136.lean"
cd "$ROOT"; python3 -I -B r136_research/verify_charged_gram136.py
```

Initial Lean attempt failed because the old Mathlib.Algebra.GeomSum module path does not exist on this Lean 4.36 build; use the actual Mathlib.Algebra.Ring.GeomSum. Strict rerun and quarter-circle scalar addendum exited 0; nine declarations, only propext/Classical.choice/Quot.sound or fewer, no sorryAx. Final exact Python rerun exited 0: 13 immutable native blob pins; 121 SU2 character orthogonality; 121 full isotypic normalization; 77 bounded character guard; 44 electric character weights; 18,422 periodic endpoint separation; 72 spectator pivot omission; 60 actual bin membership; 350 finite HS Bessel; 60 energy bin weighted bound; 360 geometric tail per actual m; 560 nested Gram identity; 300 external weight and cutoff budget; 180 retained PSD; 36 negative-H charged suppression; 32 quartic moments; 16 Schatten Holder; 64 propagated pair budget. Separate analytical AI review and genuine source replay are attributable independently, not substitutes for analytical proof.
