# Chiral moment tower, vacuum condensate distribution, and canonical nonperturbative diagnostics

26 December 2026 UTC. Research-only. Inputs root overlap_np_index_four_minimal_kernel_dec26.md §8 (all fixed |index| n finite positive separated minimal saturation), previous overlap_np_charged_saturation_continuum_target_dec26.md moving pure source calibration and selected F02 chiral Ward, Running witness fc25eb5, Clustered sectors, #953 common low-field matching. The continuum lower bound remains unproved. No grade, repo write, or implication for neutral κ.

## 1. Every finite analytic chiral moment has a nonnegative continuum constant

At finite N,d, for each fixed n≥1, index ν=±4n minimal kernel quaternionic dimension2n gives strictly positive saturated same-chiral product of 2n separated nonnegative profiles by root §8. Larger kernels fail saturation; other integer charges excluded by centered grading. Moving reference G_N v_± gives exactly pure microscopic centered stencil with positive magnitude z_{N,d} (same as previous memo, Eq15–16 of Running witness and Matching Eq1); field-order phase i^{4n}=+1. At each fixed finite number of profiles joint low multilinear convergence and G_N→G∞ imply continuum product of M_± is limit of z_{N,d}^{2n} times finite positive coefficient, hence nonnegative, not necessarily strictly positive. No need uniformity in n for fixed-n statement. The same argument does not imply positivity of arbitrary mixed-chirality finite Pfaffian products.

Selected e=0 four-space sector with completed F02 global Q, Q* annihilating Ω, Generation Thm4 local commutators/anticommutator, #953 30 low-field product matching: M_+=φ chiral bar q φ=0, M_- anti-chiral. For every distinct insertion x_i, apply vacuum Ward to odd (q_αφ)(x_i)∏_{j≠i}φ(x_j). Other bar q actions vanish; mixed anticommutator produces a∂_{x_i,αdot} with a>0. Therefore pure-chiral product has all position derivatives zero off coincidence. Generation Thm3 analytic separated functions on connected configuration space gives constants

    C_n=ω∞(φ(x_1)…φ(x_{2n}))≥0,
    odd products vanish in Z4-invariant selected state (φ→−φ).

Exact same holds in sign-reflected opposite chirality with inherited reflection phase. No diagonal-product/coincident chiral ring claim. This is on matched low algebra under selected global hypotheses, not finite all-axis AP torus with no constant spinor, nor all couplings, all source hierarchies or arbitrary vacua.

Clustered sectors Thm1(8) mean clustering, Thm2 Choquet decomposition, Thm3(10) bounded condensate expectation b_λ and chiral-related sectors, Norm charges §5 Thm4 global Ward in a.e. sector. In each sector, same chiral constancy and iterated mean clustering give product b_λ^k (for chosen chiral combo; Thm3 original B notation transforms linearly to φ). Thus selected mixture has

    b=b_λ, |b|≤B, E[b]=0 (Z4 flips sign),
    z=b², C_n=E[z^n] ∈ R_{≥0} for every n≥1.

These conclusions use only separated products and mean clustering, not a presumed local chiral multiplication law.

## 2. Exact moment-problem no-go: analytic moments insufficient

Positivity of all complex analytic moments E[z^n] is not positivity of a Stieltjes measure on z≥0. z is complex (chiral field not Hermitian). CP invariance of the *mixed* state, after conjugation phase convention chosen, imposes symmetry under b→bar b; it does not force every extreme sector to be CP invariant. Z4 on b is just b→−b. Explicit probability counterexamples satisfying both symmetries and bounded support:

- b uniform on circle radius B0>0: C_n=0 for all n≥1, while E|b|²=B0²>0. Indistinguishable by all analytic moments from b=0.
- b equally weighted on b0, i b0, −b0, −i b0: C_n=0 for odd n and C_n=b0^{2n}>0 for even n. Thus C1=0 can coexist with higher positive charged moments.
- z uniform complex circle centered c>0 of nonzero small radius R<c, with b one of ±sqrt z chosen equally. Conjugation and sign symmetric, bounded. E[z^n]=c^n for every n by angular integration, but z is not constant. Thus **even perfect tower relation C_n=C1^n for all n, C1>0, does not establish sectorwise b² constant** unless mixed/radial information or phase reality is supplied.
- If desired all C_n>0 while distribution complex, third example or a mixture of a positive z atom and centered uniform circle works.

If one proves each relevant extreme sector CP invariant in chosen physical phase (not merely the ensemble), b is real, z≥0. In that stronger case compact Stieltjes moments determine distribution of z and C1=E|b|²; C2=C1² implies var z=0. No such phase/sector assertion follows from current packets. A positive C_n in any phase always implies E|b|²≥C_n/B^{2n−2}>0 by |b| bound, but absence of all positive C_n does not imply no condensate.

Finite strict positivity for each n,N and uniform analytic source convergence still do not force any nonzero limit: cosh(ε_N t) with ε_N>0→0 has strictly positive every even coefficient, uniform on compact t, tends1. Finite-degree truncations growing with N give same lesson. Need strict lower at one fixed physical source/coefficient after cutoff and volume (plus physical separation/contact for global source); action barriers alone no such lower.

## 3. Canonical mixed condensate moments and two-phase diagnostic

Define U_k=E|b|^{2k}, in particular U_1≥0 and U_2≥U_1². Mixed moments E[b^p bar b^q] can be recovered by iterated mean clustering with separated mixed words and fixed reflection phase. Clustered sectors Eq(9) provides two-group average; fixed additional groups by iterative limit and bounded energy/profile controls, or use the following canonical spectral construction where available. These are not supplied by positivity of finite mixed Pfaffians.

On actual selected F02/Generation Hilbert space H≥|P|; let P0=1_{H=0}, joint translation-invariant vacuum projection by forward cone. In extreme sector unique invariant vector Ω_λ. For real-time or positive-Euclidean-time smeared φ(f)Ω, ∫f=1, canonical neutral condensate weight

    U_1=||P0 φ(f)Ω||² = lim_{T→∞} ||e^{−TH} φ(f)Ω||².

Indeed in each sector projection gives b_λ Ω_λ, and mixed state average gives E|b|²; equivalently from spectral representation of reflected two-point / Cluster Thm3 neutral mean. This is a robust nonzero condensation diagnostic even if every C_n vanishes. For multiple fields, iterated large positive Euclidean time gaps in energy graph domains give vacuum-compressed matrix elements ⟨Ω,B_1 P0 B_2 … P0 B_m Ω⟩; e^{-TH}→P0 strongly also in each H graph norm on smooth energy core, and field energy bounds permit successive insertion limits. In each cluster sector these factor into b and conjugates; bounded b and common estimates justify mixture averaging. This realizes mixed moments canonically in selected Hilbert space without assuming full pointwise clustering of mixture. If direct-integral identification beyond low algebra is unavailable no need assume it: Cluster Eq(9) provides mean formulation on same low fields. Compact support and Stone–Weierstrass of polynomials b,bar b show total mixed moment sequence determines unique pushforward law of b, even if original sector Choquet decomposition or sectors with same b nonunique.

For U1>0 define the dimensionless invariant

    Δ_cond = (U_2 − |C1|²)/U_1²
           = E|b²−E b²|² / (E|b|²)² ≥0.

It is invariant under arbitrary nonzero complex source rescaling b→c b, including finite coupling-dependent factors when evaluated at fixed physical scale. Equivalently test U2/U1²≥1 (radial spread) and |C1|/U1≤1 (phase coherence). Δ=0 iff z=b² constant a.s.; since U1>0, z≠0. With Z4-invariant measure, pushforward b has exactly two values ±b0 with equal probabilities; all C_n=C1^n, U_k=U1^k. This is a *vacuum condensate distribution* test of expected SU2 quantum ring, not full local operator identity nor proof there are exactly two inequivalent sectors (multiple sectors may share condensate value). Δ>0 means condensate values not restricted to standard single pair. U1=0 means b=0 almost surely and every C_n=0; set Δ undefined, not zero. If U1>0, at least two chiral-related sectors by Cluster Thm3, whether or not C1 positive. For C1>0 previous positivity theorem already gives U1>0.

## 4. Scheme-independent NP asymptotic from neutral projection (phase cancellation immune)

Use normalized positive-time test f_r=r^-4 f(·/r), ∫f=1 and reflected support separated. Then P0 φ(f_r)Ω norm squared is U1 independent of r. Running witness Eq19 gives neutral norm ||φ(f_r)Ω||²∼c_f r^-6/[log(1/r)]², c_f>0 fixed separated reflection profile in matched normalization. Thus

    D_cond(r)=||P0 φ(f_r)Ω||²/||φ(f_r)Ω||² ∈[0,1]
       ∼ (U1/c_f) r⁶ [log(1/r)]²   if U1>0.

This quotient cancels all finite nonzero field rescaling/phase, independent of choosing pure or mixed state phase. Physical coupling calibrated via independent running witness g_R² log(1/r)→4π²/3 for pure SU2. Conditional U1>0,

    lim_{r→0} g_R²(r) log D_cond(r)=−8π²,
    D_cond(r)=O(g_R^{2M}) for every M.

A genuine nonzero physical beyond-all-orders short-distance response if U1>0, even if all C_n cancel. This is not subtraction of perturbative series: exact zero-energy projection defines the observable; flatness follows from exact asymptotic rate. Do not assert perturbative uniformity in T→∞ or single-instanton dominance merely from rate matching; not a neutral local κ correction. If U1=0 then D_cond identically zero. For any positive charged C_n, an alternative ratio dividing scaled 2n same-chiral constant numerator (r^{8n} C_n times fixed profile) by product of n scaled neutral pair readers (each r²/log²) yields r^{6n} log^{2n}; calibrated SU2 rate −8π² n and all ordinary perturbative coefficients zero in pure integer-chiral index-zero prescription. These are physical asymptotics, not fixed-N β-first rates.

## 5. Neutral UV/mixed short-distance data do not force vacuum atom

UV neutral running and nonnull local fields do not establish U1>0: they constrain high-energy spectral density, while P0 is exact zero-energy atom. For illustration, scalar positive Källén–Lehmann measure ρ(s)≍s/[log(s/μ²)]² for s≥m0²>0 gives positive reflection-positive two-point with leading r^-6/log² at short separation and no zero-energy atom (change variable u=r√s in Euclidean massive covariance). This is an illustrative spectral counterexample to inference from UV asymptotic, not a model satisfying complete SYM Ward and non-Gaussian packets. Additional finite short-distance mixed cumulants likewise need a theorem linking them to zero-energy support; no such bound in present inputs. The fact chiral local field nonnull at UV doesn't force vacuum overlap: closed chiral vectors of positive energy may be exact in Hilbert supercharge complex. Cluster Thm3 explicitly says neutral mean |b|² unknown whether zero. Need positive lower of separated charged relative-intensity or neutral P0 projection as independent long-distance supplier.

## 6. Mixed chiral–center anomaly and conventional quantum ring supplier

Pure adjoint SU2 has Z4 chiral and Z2 electric one-form center symmetry. On external center B=w2(SO3 bundle), ν≡P(B) modulo4 up to orientation (sign immaterial for value2), so choose spin T4 B12+B34 with Pontryagin square2 modulo4, ν≡2. Z4 generator gives fermion measure phase exp(iπν/2)=−1 (theta→theta+2π phase). This concerns partition functions with nontrivial background, not trivial B=0 selected vacuum moment. In such background massless empty partition vanishes due index forced zero modes; cannot normalize by it. For a separately constructed admitted external B massive measure with positive m and fixed θ weighting exp(iθν/4), Z_B(2π,m)/Z_B(0,m)=−1 exactly since all n=ν/4 half-integers, positive denominator at θ=0. A θ-independent local B counterterm cancels in ratio. This gives potential scheme-independent mixed anomaly diagnostic at distinct background, conditional access to its actual measure/continuum; no forced nonzero trivial-background condensate. Topological response of ν=±2 singly-saturated marks in external B also distinct from index-four pair. Do not assume current trivial center AP packets include all such sectors.

Primary: Gaiotto–Kapustin–Seiberg–Willett arXiv:1412.5148 §7.4 and Pontryagin-square discussion §6, https://arxiv.org/pdf/1412.5148 . They describe standard SYM confinement and N chiral vacua as expected low-energy description with anomaly inflow, not deriving a microscopic continuum lower bound from index congruence alone. Anomaly matching obstructs unique symmetry-preserving trivially gapped vacuum with unbroken center and no nontrivial TQFT. Alternatives include massless realization, center breaking/topological order, chiral breaking. Present packets do not supply mass gap, unbroken full one-form center on all backgrounds or no TQFT. Even conditional chiral breaking is not a theorem that particular scalar λλ condenses; need order parameter identification/chiral ring.

Conventional primary CDSW arXiv:hep-th/0211170 §2 Eqs(2.9)–(2.13), https://arxiv.org/pdf/hep-th/0211170 : pure SU(N) classical chiral ring S^N=0 receives nonperturbative correction S^N=Λ^{3N}+{barQ,X}, using instanton hS^N h=Λ^{3N} input. They distinguish exact chiral ring operator relation from stronger ordinary Fermi nilpotence relation deformed with polynomial unknown. If one proves our selected physical source/coincident chiral representative matches that nonperturbative quantum ring, SU2 b²=nonzero common scale sectorwise by supersymmetric Ward and clustering, hence Δ=0 and U1>0. But importing conventional quantum ring as premise would assume the very instanton/local contact supplier this project seeks to establish. Our finite index tower, low local Ward and conditional physical qO do not automatically identify coincident quantum chiral relation. A precise alternative rigorous supplier is a local physical operator identity M_+²=c·1+bar q X with c≠0 in same source and coincident scheme and compatibility of diagonal chiral product with separated factorization; would force condensate in any clustered SUSY sector. It is not currently constructed (higher weight6 local cohom and local Ward contact extension missing).

## 7. Concrete remaining work

Best strict lower supplier is either positive renormalized relative-displacement intensity for some fixed separated index-four or higher n marker (previous memo), or positive neutral zero-energy projection U1 on same matched low algebra. First implies second; second may hold with all charged C_n canceling. If U1>0 test Δ using mixed fourth condensate moment U2 and C1, to distinguish conventional single pair from nontrivial condensate distribution; no arbitrary field scale. To establish expected operator chiral ring require local source matching at weight6, nonperturbative coefficient and chiral-exact remainder, not just tower analytic moments. No grade or repo write.
