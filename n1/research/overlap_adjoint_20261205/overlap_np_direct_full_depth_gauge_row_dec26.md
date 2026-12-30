# Direct full-depth flat gauge-curvature row supplier for the running KJ covariance

26 December UTC. Independent Dot lane, follow-up to overlap_np_marked_KJ_shell_drift_dec26.md. No repository or score writes. This proves a direct composed-row estimate for the explicit classical Gaussian blocking prescription, stronger than a per-stage contraction and valid with fixed variable ratios. The exact donor-predictor identification is stated as a separate premise, not inferred from a numerical check.

## 1. Sources and the exact conditional scope

Actual Fixed Kernels 2defd13a61842e148cf526e84dd05a93ce149c19 §2 invokes November Theorem 8.1 for A_0, including restored longitudinal term, with row estimates for fine differences and nonprincipal alias zeros. Phase 74ff4c73469dbef9ecc1b11e5e54a8da1c763000 §§2–3 identifies the full curl law under root-fixed tree changes and complete Gaussian Schur complement. Integration 6733e4b85872a5f19ef58c725d7b51242c4d2bd8 §1 uses J gauge averages, fixed normalized noise, actual neighboring ratios and finitely delayed constants. Stationary 2aed01970a66f66d323d33ed362d1e66aabe5280 §§1–2 invokes donor Definition 3.1 and Theorem 8.1 through transitions. Gauge rows dfb7646472768599e21d88fb0d9a6865e7f97a21 Theorem 1, Lemmas 1–7, gives the explicit row for straight average and for the rooted variant Q'=Q−dτ, but §6 expressly leaves identification with the November donor unproved. Use the actual donor if Q_r has precisely this straight average modulo gradient, with fixed stiffness k>0. Otherwise the direct formula below is a conditional new supplier; the one-step childwise proof in §2 only needs the donor row properties already cited in Fixed Kernels.

The classical unit predictor has no feedback from physical β, fitted wave, W or occupied determinant (running 52565373e8e22a80c3396679b6485691534042a8 §1). Normalize population and color metric as in previous drift memo. No physical perturbative coefficient equality follows.

## 2. The unaveraged exact moment follows directly from the cited donor row

For one actual ratio L the full untruncated potential lift has coarse Bloch row

 (AB)(u)=Σ_l exp[i(p+2πl)·u/L] A_l(p) B_0

on B(v)=exp(ip·v)B_0. The principal A_0(0)=L^-1 Id and l≠0 aliases vanish through first order, by Fixed Kernels §2 (J≥6). Therefore on a linear coarse potential B_μ(v)=Σ_ν T_{νμ} v_ν (differentiate plane waves at p=0, justified by exponential row moments),

 (AB)_μ(u)=L^-2 Σ_ν T_{νμ}u_ν + constant vector independent of u.

The derivative of the principal matrix produces the latter constant, and the l≠0 terms produce neither a constant nor an affine function. In particular d_1 AB=L^-2(T−T^T) on every fine plaquette, including all within-cell offsets. For an oriented clover the same identity follows by finite averaging of its signed plaquettes. This is the exact childwise constant-curvature moment, no averaging of children. Midpoint conventions change the constant potential term only. Color is a spectator in the linearized gauge field, so the statement holds for every adjoint component.

The rooted gauge-gradient identity implies d_1 A annihilates coarse gradients. For a fixed nearby coarse root v, represent every coarse link through its axial strip in the tree gauge at v. The difference from the original potential is a gradient, so the full row is unchanged. The axial strip for a link a distance r from v contains O(1+r) plaquettes at O(1+r) distance, independent of total fine depth. Fixed Kernels §2's j=1,2 fine-difference row sums therefore give, with P fixed and κ smaller than the strip rate,

 ||d_1 A(u,·)||_{(1+dist)^P exp(κ dist),parent(u)} ≤ C_j L^-2,
 ||Δ_{fine} d_1 A(u,·)||_{same,v} ≤ C_j L^-3,

where v lies within a bounded number of coarse sites of parent(u). For the second row use the same root v for both fine positions and convert the actual difference before selecting representatives; one must not differentiate a discontinuous choice of axial root.

These estimates give the no-spin version of fullcover_gradezero_realization a6f063b9e6f5b56cd5ce8fe8470bc22e8a498598 §2. On a coefficient c with zero total constant-curvature moment subtract the row at the assigned fine root. For a displacement D≤L, telescope Δ_fine d_1 A over D links in a common coarse strip; factor C_j L^-2 D/L. If D>L bound both rows separately using their own local strips, giving weight ratio (1+D/L)^P/(1+D)^P≤C L^-P. Exponential coarse length is C+C D/L plus local row lengths, paid by 6κ_out≤L κ_in and spare attached strips, exactly as Phase(4). Normalizing by L², the zero-reading contraction is C_j/L, and arbitrary c has C_j bound. This is pointwise in the child root, uniform in its offset, and does not use color singlet invariants or spin slots. If the ratios were chosen to cover these pre-ratio constants, it gives the depth-uniform estimate required in the previous drift memo. Do not retrospectively increase a frozen ratio solely to force this contraction. The next sections give a stronger proof independent of that issue.

## 3. Variable-order cumulative flat classical filter

Assume the actual unit classical row is the straight-rooted prescription of Gauge rows (1),(15), or a gradient-equivalent donor. Let level s be coarse, N fine, M=M_{s,N}=a_s/a_N. Set v(p)_μ=e^{ip_μ}−1, and use |f|²(p)=f(p)f(−p) on analytic symbols. For one step Q has diagonal symbol q_L(z)_μ=L r_L(z_μ)g_L(z)^J, where r_L is uncentered straight average and g_L is the four-dimensional centered average. Then q_L(z)v(z)=g_L(z)^J v(Lz). Cumulative straight filter at any fixed s<N is

 q_{s,N}(z)_μ=M r_M(z_μ) G_{s,N}(z),
 G_{s,N}(z)=∏_{i=s}^{N−1}g_{L_{i+1}}(M_{i+1,N}z)^{J_{i+1}}.

Use centered boxes with odd ratios, so all tiling identities for r and g hold exactly. Rooted changes are coarse gradients; composition with later averages preserves gradients and hence their curl effects vanish. Stiffness k is the fixed unit noise coefficient. The coarse diagonal potential representative D_{s,N} is obtained by the single-step recurrence

 D_i(p)_μ=k^-1+L_{i+1}^-2 Σ_l |r_{L_{i+1}}|²(z_{l,μ}) |g_{L_{i+1}}|^{2J_{i+1}}(z_l) D_{i+1}(z_l)_μ,
 D_N(z)=1/|v(z)|².

The Fourier aliases are z_l=(p+2πl)/L for the particular step. The recurrence follows by completing squares as Gauge rows Lemma 1; the variable J only changes q. Expanding to width M gives exactly the cumulative bare term M^-2 Σ_l |r_M|² |G|²/|v(z_l)|² plus one noise term for each intermediate width M_{s,t}. Write

 Δ=M²|v(p/M)|²,  h=|G(p/M)|²,
 ℓ_μ=|r_M(p_μ/M)|² h,
 D_{s,N}=ℓ/Δ+R,  b_μ=ℓ_μ+Δ R_μ,
 e=h^-1−Σ_μ |v(p)_μ|² R_μ/(ℓ_μ b_μ).

Here b_μ is not the schedule's cutoff b_s or running β_s. The exact algebra of Gauge rows (4),(7)–(9) holds:

 P_s=diag(Δ/b_μ)−[v(p)_μ v(−p)_ν/(b_μ b_ν e)],
 Δ e=Σ_μ |v(p)_μ|²/b_μ.

In particular P_s kills gradients and D_s is an inverse representative on curl covectors. All expressions on real p=0 are understood by analytic extension, with the harmonic constant removed in covariance calculations.

For completeness the variable-order uniform bounds do not require a constant J plateau. Let J_* be the lowest subsequent index, and J_{i+1}≤J_*+(i−s) (actual order increases by at most one per step). Each G contains g_M^{J_*} by exact tiling, with remaining powers J_{i+1}−J_*. At aliases z_l=(p+2πl)/M and a fixed complex strip in p, each extra centered average has modulus at most exp(C κ/M_{s,i}), since its imaginary coordinate multiplied by L_{i+1} is Im p/M_{s,i}. The product is bounded by exp[C κ Σ_{i≥s}(J_{i+1}−J_*)/M_{s,i}]≤C_κ because M_{s,i}≥3^{i−s}. The cumulative alias bound is therefore

 |G(z_l)|≤C ∏_ν(1+|l_ν|)^−J_*,

the basic g_M bound from Gauge rows Lemma 3. The straight factor r_M has the same componentwise bound to power one. Nonprincipal denominators obey |M²|v(z_l)|²|≥c(1+|l|)² on a small absolute strip, as that lemma.

At the principal real cube p∈[−π,π]^4 the first box factor is bounded below by (2/π)^4; subsequent factors have log lower bounds −C |p|²/M_{s,i}². With weights J_{i+1} their sum is finite, bounded by C(J_*+1). Thus G is bounded below by c_{J_*}>0. The cumulative bare nonprincipal alias part of R is absolutely bounded by the preceding summable envelope. Noise terms are bounded by C_{J_*} M_{s,t}^-2/k, also summable. Same exact proof as Gauge rows Lemma 4 then gives analytic ℓ,R,b,h,e,P_s with strip bounds c_{J_*}, C_{J_*}, |Δ|≤C|p|² and |P_s|≤C_{J_*}|p|². Use first real lower bounds, then a reduced analytic strip by Cauchy estimates for ℓ,b,h,e. No parameter is multiplied at each scale. These finite bounds depend on the starting smoothing index and fixed stiffness, and belong to Integration (3) if this finite list is admitted at the time of schedule choice.

These quantities converge analytically at fixed s as N→∞ on a smaller strip. For fixed alias l, each additional factor is 1+O(J_{i+1}|p+2πl|²/M_{s,i}²) in the product, summable; r_M and M²|v(p/M)|² have their elementary limits. The same alias envelope yields uniform dominated convergence for the nonprincipal sum, and the noise series is uniformly Cauchy. Cauchy estimates give fixed-order derivative convergence. No convergence of a physically fitted scalar history is needed for this unit classical filter. If donor's normalized noise varies by level, the same proof applies with its actual bounded inverse stiffness replacing k^-1 in the summable noise terms; do not assume this variation without checking.

## 4. Direct exact composition, with no repeated normalized-row loss

At one step the minimizing lift modulo gradients has Fourier block

 A_l^{(i)}=L_{i+1}^-4 D_{i+1}(z_l) q_i(−z_l) P_i(p) + v(z_l) times a longitudinal row,

by Gauge rows (5). Here normalization of aliases is the ordinary expression B(y)=e^{ipy}B_0 and fine expansion Σ_l e^{iz_l x} A_l B_0, not orthonormal amplitudes. Inserting two adjacent blocks produces P_{i+1}D_{i+1} between them. It equals I−E v v^* /(v^*E v); the second term kills q_i(−z_l)P_i because v(−z_l)^T q_i(−z_l)P_i=g_i(−z_l)^J v(−p)^T P_i=0. Every intermediate pure gradient is also killed in the final curl, by rooted covariance. It follows inductively, with nested alias indices identified as the width-M alias, that the literal full-depth fine curvature row is

 B_{N,s;l}(p)=M^-4 d_1(z_l) D_N(z_l) q_{s,N}(−z_l) P_s(p).                (1)

This is a finite matrix identity on the nonzero momenta. It does not use a zero-reading estimate or an approximation of the full conditional Schur complement. Since the right side admits the analytic extension established below, the same identity holds at p=0, where constant coarse potential has zero curl. At fixed-period zero harmonic covariance is removed separately. The identity is insensitive to the donor's analytic gauge-completion gradient, but still requires the classical average and stiffness normalization actually used.

For l≠0, estimates in §3 give

 ||B_{N,s;l}(p)||≤C_{J_*} M^-2 (1+|l|)^−1 ∏_ν(1+|l_ν|)^−J_*.

Indeed d_1(z_l) costs O((1+|l|)/M), D_N costs O(M²/(1+|l|)²), q costs O(M) times the smoothing product, and P_s has an O(1) bound. Each additional fine difference multiplies by v(z_l)_ν or its reverse, giving the extra M^-1 and a factor (1+|l_ν|). For one fine difference or any fixed j<J_* the sum of these bounds over l is finite uniformly in M.

At l=0 the apparent principal denominator Δ=M²|v(p/M)|² cancels analytically, not just on real p. In the first term of P_s it cancels against its explicit Δ. In the rank-one term let q=q_{s,N}(−p/M), B=diag(b_μ^-1), R_B=diag(R_μ/b_μ). Using v(p)_μ=M r_M(p_μ/M) v(p/M)_μ and centered even G,

 q B v(p)=M² G^-1 (I−Δ R_B) v(p/M).

The term proportional to the fine gradient is annihilated by d_1. Thus

 d_1 q B v(p)=−M² G^-1 Δ d_1 R_B v(p/M).

Insert in (1). The rank-one contribution is now analytic, with bound C_{J_*} M^-2 |p|³; the first term is M^-2 d_1 q B, bounded by C_{J_*} M^-2 |p|. This remains true on the common smaller strip and at complex null momenta. An extra fine difference costs M^-1. Therefore the principal alias poses no inverse-Laplacian singularity in the lifted curl row.

Sum aliases and shift the coarse p contour as Gauge rows Theorem 1 proof. The full kernel is periodic under p→p+2πe (the aliases permute) and analytic on the smaller strip, including its gluing faces. The bound from the Fourier phase is exp(−κ |u/M−v|_1), so

 Σ_v exp(γ_s |v−parent_M(u)|) (1+|v−parent_M(u)|)^P
            ||Δ_fine^j d_1 A_{N←s}(u,v)|| ≤ C_s M^-2-j, j=0,1.            (2)

The parent is the centered width-M cell. Choose smaller γ_s to pay the fixed moments and the summation, independent of N and all later ratios. This is a direct full-depth estimate: no product of scale polynomials, no new ratio choices and no depth-dependent constants. It can also be periodized at the physical torus by absolute image sums.

Since the composed curl kills every coarse gradient, express its coarse potential row using local axial strips about parent_M(u). After multiplying (2) by M² to use physical curvature units, this becomes the desired unit curvature-to-curvature row with finite moment and exponential bound C_s. Strip length powers are paid once, not at every history step. For a first difference use one common parent root for the nearby fine endpoints, as §2. The exact constant-curvature test from §2 composes multiplicatively, giving M^-2 per raw fine plaquette, thus Id for the normalized curvature-to-curvature row. This proves properties (i) and (ii) of previous drift note. The constants and inverse rates depend on J_* and fixed unit data, and can be included in the finite delayed list in Integration (3)–(4); property (iii) follows only if this list is allowed before selection of the eventual schedule, or existing delay already dominates these constants. Pointwise estimates do not need to average any child or modify the actual ratio.

For fixed s and physical x, choose a sequence fine sites u_N with a_N u_N→x. Each normalized alias M² B_{N,s;l} converges analytically at fixed l: elementary factors M d_1, M²|v|², r_M,G and P_s converge by §3 and by the pole-cancelled principal formula. The uniform summable envelope gives uniform convergence in p of the normalized phased sum to a continuous kernel in x/a_s. For x outside coarse parent boundaries the chosen axial-strip conversion is a fixed weighted linear map, so its output row also converges; any other choice gives the same curl functional. This proves fixed-s cumulative row convergence without assuming arbitrary ordered kernels in the physical interacting fit converge.

## 5. Actual coarse classical covariance, not bare Maxwell substitution

The effective coarse Hessian is P_s above, not the bare Wilson Hessian. For a curl source l annihilating v(p), P_s D_s l^*=l^*. Therefore the exact unit curl covariance is d_1(p) D_s(p) d_1(−p)^T in the proper adjoint conventions. Gauge fixing only changes longitudinal terms and cannot change it. The overall fixed color metric is a spectator.

Since ℓ_μ(0)=1, Δ=|p|²+O(|p|⁴), and ℓ,R have uniform analytic derivatives at the current index, this symbol is the continuum Maxwell curl multiplier plus an O(|p|) remainder with |∂^m remainder|≤C_s |p|^{1-m}, m≤6. This holds in any fixed oriented clover/plaquette basis with correct link midpoint phases (their Taylor differences are O(p)). Its same-duality projection is a constant tensor plus this remainder by the usual 't Hooft identity; the generic duality multiplier has angular degree zero. No free continuum approximation to the row itself is being substituted.

Dyadic Fourier integration by parts gives generic infinite-lattice kernel O((1+|R|)^−4), first difference O((1+|R|)^−5), same-duality remainder O((1+|R|)^−5). For generic duality on the finite periodic lattice the exponent four is not absolutely summable in four dimensions: use discrete dyadic momentum summation by parts instead. At shell radius ρ≥c/n there are O(n⁴ρ⁴) modes, normalized symbol derivatives O(ρ^{-m}), and summation by parts supplies (1+ρ |R|)^−m for a largest displacement axis. Thus the shell kernel is O(ρ⁴(1+ρ dist)^−m), with lowest shell O(n^-4), and sum gives the uniform dist^-4 bound for m>4. The first difference gains a ρ and is absolutely summable; same-duality remainder is absolutely summable. For same duality the constant symbol contributes delta, plus the omitted p=0 constant −tensor/n⁴ on the finite period. Keep that term until the volume limit.

Apply the cumulative row (2) to this exact coarse covariance and use the gauge-only first-difference/constant-moment proof in previous drift memo. The normalization of the full AP spin cross-pair is independent and unchanged. This establishes its cumulative scalar envelope (C), including fixed-s cutoff convergence by the preceding row convergence and covariance convergence, and separate volume limit by the periodization estimates and free AP spin limit from global_free_baseline §3. With the finite list of constants delayed, D_s≤S_s^.1. Thus the fit-dependent pure Gaussian drift in Abel identity is o(β_q^-1), genuine stationary drift retained, and its stationary denominator may be frozen at negligible error. No physical fit derivative or arbitrary analytic history has been invoked.

The two remaining gates are distinct: (a) verify the precise donor classical predictor identification if not accepted from November Theorem 8.1's explicit Q_r; (b) identify the physical complete degree-two factor table with the artificial radial Gaussian covariance derivative and include all other terms, possible cancellation of the growing stationary jump log L. This row theorem closes the analytic gauge-only cumulative covariance supplier for the stated explicit blocking law; it does not prove the full physical marked coefficient or an equality to the ordinary one-loop value.

## 6. Exact donor identification VERIFIED after initial write

Fetched the actual public November manuscript directly from the immutable repository commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02, file continuum-yang-mills-theory.pdf, blob 693327be07b624cd7c98344da10f6c6bab533fbb. The repository archive gives SHA256 1b010c933d7fa42ac693b6f3fba27ff1a7b9e32564d811ba5f66e10c814fac24; the stream was read through pdftotext without a local file. This is the actual cited donor, not a secondary extraction. Definition 3.1 p15 specifies 0≤J_j−J_{j−1}≤1, odd L_j≥3. Theorem 8.1 p48 explicitly gives fine difference bounds for A0 and T on all child offsets through J−2, nonprincipal zeros at least J, principal A0,0(0)=L^-1I, and the exact Ψ curvature-response identity. It requires sufficiently large ratios for its two-/three-form positive decomposition, but the other linear properties hold for odd L≥3.

The required formula identification is exact: §8.3 pp52–55, (8.2)–(8.3) defines precisely the variable-history box and line factors G and q used above; (8.9) and its expanded covariance are the diagonal G_m (our D_s) with bare Wilson pole and fixed κ^-1 independent noise, accumulated at each step with the L^-4 counting factors. (8.10) and (8.13) give the same analytic split D=ℓ/Δ+R and e regularization, and (8.12) the exact precision P_s with elementary projection K_m G_m v=v for covectors transverse to gradients. Thus §3 even has a direct donor proof of the analytic bounds; our fixed-level analytic convergence is an added dominated-series argument. §8.4 pp55–56 (8.15) is literally the transverse minimizer alias L^-4 G_l f1,l^* K'c plus a fine gradient, and (8.16) is the stationary response relation. Hence the telescopic P D cancellation in (1) uses the actual donor kernel.

Finally §8.7.2–3 pp72–73 proves the exact rooted derivative Q_r=Q_1+d'_0 ψ and Q_r d_0 u=d'_0(u|roots). Its tree-slice correction A_tr=A_0+d_0 φ, eq(8.36), preserves the coarse response and stationary equation. Therefore all rooted changes, including variable cellwise trees, are genuinely gradients at this flat numerical level; each subsequent curl response annihilates them and the direct full-depth formula is unchanged. This discharges the donor-identification premise left open by Gauge rows §6. No actual fit or interacting coefficient theorem is imported by these identities. The row constants and rate bounds are of the donor's C_J,c_J type, independent of depth and preceding/finer ratios, with exactly the finite-stage dependencies allowed by Integration (3)–(4). The direct proof requires no retrospective ratio increase. Whether a previously chosen delay also dominates every additional fixed moment/constant must still be checked if applying to an immutable fitted history, rather than taking the permitted finite lists at construction.
