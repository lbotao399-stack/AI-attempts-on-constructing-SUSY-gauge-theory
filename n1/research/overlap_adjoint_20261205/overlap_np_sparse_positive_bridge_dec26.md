# Positive-mass matrix-free overlap bridge: actual 4^4 gauge acceptance and a controlled massless route

26 Dec 2026 UTC; Li Botao, operator. Research-only. Companion `overlap_np_gauge_pilot_v2_dec26.md` describes exact collar, centered source archives, sparse sign benchmark and remaining Ward problem. All-axis AP literal donor overlap; periodic gauge links, trivial external center. No stationary massless simulation, physical K–J or kappa measurement, or score claim.

## 1. Exact ideal target and gauge-block correction

Use actual augmented gauge law G(U,V)=product over faces exp(beta Tr P/2) f(V_p) f(P^-1 V_p) from `gauge_weight.md` b48862a87ad76d1e70707bb647f582671a73238f. Integrating one independent Haar auxiliary V_p per plaquette gives the exact convolution collar. Positive massive Majorana orientation is fixed by `measure_and_chiral.md` 1fd51842e3580d4434ec28a75565c891257b1d13. S=sign H, Γ=chir, D=(I+ΓS)/2, D_m=m+(1-m)D. Normality and overlap circle give

    A_m=D_m†D_m=m²I+(1−m²)(2I+ΓS+SΓ)/4, m² I≤A_m≤I.

Pf(CD_m)>0, Pf(CD_m)²=det D_m, and det A_m=(det D_m)², so Pf(CD_m)=(det A_m)^1/4. One complex pseudofermion φ with density exp(−φ†P_m φ), P_m=A_m^−1/4, integrates to det(P_m)^−1. No Dirac doubling. Physical massless ratio requires subsequent undivided source reweighting.

Use K_g, a fixed random-scan mixture of local U/V and occasional independent global Haar proposals with gauge-only Metropolis. Each is reversible w.r.t. actual G, their mixture and fixed power K_g^M likewise. Propose U',V' with K_g^M with φ held fixed, then accept the entire block by

    min(1, exp[−φ†P(U')φ+φ†P(U)φ]).

This follows directly by detailed balance, since G(U,V) K_g^M((U,V),(U',V')) is symmetric. Ferried determinant expensive action needed once per block, not once per link. No stochastic-log-determinant inside MH. Global Haar move has support everywhere, but is practically negligible. For φ use pCN: φ'=sqrt(1−a²)φ+aη, η standard complex Gaussian. Its proposal is reversible w.r.t. exp(−||φ||²); acceptance corrects the Q=P−I quadratic. This is exact for declared P in ideal arithmetic, without fractional conditional refresh. Both subkernels preserve joint target, composition invariant. Floating numerical acceptance and mixing are separate.

Improve K_g using gauge-only HMC with symmetric leapfrog, Haar-compatible momenta and exact gauge Hamiltonian correction, followed by the whole pseudofermion correction. Force for f>0: X log f=−240² X a/(1−240²a)^2, a=2−Tr P. Include both auxiliary factors and Wilson derivative; zero-weight boundary requires reversible rejection convention or step adjustment. No need to differentiate overlap determinant during surrogate evolution. Current implementation uses only tiny random-scan increments and is not a mixing solution.

## 2. Positive finite-polynomial model and exact-real TV envelope

Pinned actual collar implies H²∈[1/2,169]. Degree400 exact Chebyshev interpolation p of x^−1/2 over this interval: Bernstein ellipse ρ=11/10, analytic bound M<4, coefficient contour/geometric tail bound gives

    ||H p(H²)−S||≤2080(10/11)^400=ε_S≈5.7675221577e−14.

Set S~=H p(H²), Ã_m=m²I+(1−m²)(2I+ΓS~+S~Γ)/4. Hermitian with ||Ã_m−A_m||≤δ_m=(1−m²)ε_S/2, spec in [m²−δ_m,1+δ_m]. At m=.95, δ_m≈2.8116670519e−15. B=I−Ã_m with ||B||≤q=.09750000000100285 (explicit exact-real slack). Degree p=15 binomial P=Σ_{k=0}^{15} c_k B^k, c_k=(1/4)_k/k!, c_0=1. As c_k decreases and ≤1, absolute error q^16/(1−q), relative error ε_P≤q^16(1+δ_m)^1/4/(1−q)≈7.3896971583e−17. P is positive over whole enlarged spectral interval. For smaller positive masses use positive rational quadrature or a multishift rational approximation with uniformly proven relative error on the interval; shifted solve residual/error ≤||residual||/(m²−δ_m+shift), accumulated with rational weights. Matrix-free A application needs two sign matvecs, no dense D/H².

By Weyl's inequality, each ordered eigenvalue changes by ≤δ_m; log determinant change of A to Ã with factor 1/4 at most n[−log(1−δ_m/m²)]/4. The relative scalar approximation gives |log det P+log det Ã/4|≤n[−log(1−ε_P)]. Thus exact vs approximate unnormalized gauge-density ratio lies in [exp(−B_env),exp(B_env)],

    B_env=n[−log(1−ε_P) − log(1−δ_m/m²)/4].

Normalized likelihood ratio in [exp(−2B_env),exp(2B_env)] implies TV≤tanh(B_env). At n=3072, B_env≈2.6196544838e−12 for exact-real polynomials and stationary marginals. This envelope does NOT certify floating coefficients, recurrence, accept/reject or equilibration. Those need separate directed error bounds.

## 3. Lazy exact-real acceptance for fixed polynomial

I contribution cancels in gauge correction, as in pCN. Let Q=P−I, v_k=B^kφ, Q_k=Σ_{j=1}^k c_j Re<φ,v_j>. For k<p,

    |φ†Qφ−Q_k|≤c_{k+1}||φ||||v_k|| q/(1−q),

and remainder zero at k=p. For old and candidate compare log u to interval of −ΔQ; accept if below lower bound, reject if above upper bound, otherwise extend the larger tail. This implements the fixed-degree polynomial decision in exact arithmetic, NOT an uncontrolled adaptive truncation. Actual rounding unvalidated; a future directed implementation enlarges tail by verified rounding errors. `audit_overlap_sparse_bridge_lazy.py` compared independent dense full polynomial eigencalculation at 2^4: 212 interval/decision checks PASS, maximum full-action discrepancy 7.77e−16, max lazy degree4. Floating regression, not certified acceptance.

## 4. Executed 4^4 actual gauge-block pilot

Command:

    python3 -I -B -W error pilot_overlap_sparse_positive_bridge.py --shape 4,4,4,4 --steps 1000 --blocks 4

Two independent seeds361,913, n=3072, beta6, bridge mass .95, no fitted RG sequence. Each block 1000 gauge-only random-scan U/V transitions; whole-block pseudofermion correction and pCN update. All 8 whole gauge blocks accepted, 7/8 pCN accepted. One global Haar proposal rejected. Lazy degrees 1–3 of possible15, min interval decision margin .0097704, imaginary quadratic residual≤5.66e−16. Runtime9.47s and8.67s per chain. Maximum recorded plaquette chord≤.003445<1/120. Plaquette means drifted ~.99999974→.99999915, plainly un-equilibrated. A near-unit positive bridge and tiny moves yielding high acceptance do NOT demonstrate useful chain mixing, practical small-mass determinant sampling, or stationary gauge expectation. No MCMC precision or massless inference.

Artifacts SHA256:
- `pilot_overlap_sparse_positive_bridge.py`: `a804c2ca2989440c347125f81c22c762e095e80a0e34c028d5a4bad9304af349`
- `pilot_overlap_sparse_positive_bridge_4444.jsonl`: `1dca492a10eb4c2de482bcf60a9259da3ec7d76a5ba41502c70511af7de0b5d5`
- `audit_overlap_sparse_bridge_lazy.py`: `f1a9590de3fc8ce3a391ccc3e083177ab6ae261bbff352e8fb848b64be212a84`

Receipt records actual local/whole-block accept/reject, exact-real approximation estimates, attempted degree, decision margins, plaquette marks, timing. Does not contain stationary gauge or massless source averages.

## 5. Positive mass ladder: exact conditional determinant estimator and variance criterion

For exact bridge b, φ|U has complex Gaussian law with covariance P_b^-1. For a<b, A_a≤A_b, P_a≥P_b (common eigenbasis). Thus

    W_ab(φ;U)=exp[−φ†(P_a−P_b)φ]∈[0,1],
    E_b(W_ab|U)=det(P_b)/det(P_a)=Pf(CD_a)/Pf(CD_b).

This is exact unbiased nonnegative determinant-ratio estimator, NOT exponent of unbiased stochastic log determinant. It can be measured in a stationary joint bridge or with exact conditional refresh. pCN iterations do not by themselves give independent samples. Approximate positive polynomials introduce the separately controlled model bias, numerical errors and possible chain equilibration errors.

Second moment explicit: common eigenbasis r_j=p_{a,j}/p_{b,j}≥1 gives E W=∏r_j^−1, E W²=∏(2r_j−1)^−1, hence

    E W²/(E W)² =∏ r_j²/(2r_j−1),
    log ratio ≤ Σ (r_j−1)².

Because r_j≤sqrt(b/a), imposing n(sqrt(b/a)−1)^2≤c ensures conditional relative variance≤exp(c)−1. At n=3072 and c=1 choose log(b/a)≤2 log(1+1/√3072)≈.0358 (~63 worst-case conservative rungs .95→.1); c=.1 gives .0114. Actual spectral windows permit larger steps. This is conditional determinant noise only, not gauge variation/chain mixing. Practical ladder: multiple bridged masses, corrected replica exchange, reliable coordinated gauge moves with determinant block acceptance, sufficient over-dispersed starts, measure per-rung weight overlaps and physical source ratios on the same configurations. Include full numerator/denominator correlation, not separately fitted estimates. A useful chain still needs quantitative mixing or controlled uncertainty beyond the current pilot.

## 6. Terminal massless minors: explicit low modes and positive high-mode estimator

At fixed U decompose common A_m eigenspaces into low and high singular modes of D, including exact kernels and quaternionic pairs, with verified spectral window and original ordered orientation. Common because A_m=m²+(1−m²)D†D. On high modes with singular value≥s>0, the determinant-ratio Gaussian identity extends to a=0 with finite P_0, nonnegative weight and same variance formula. Compute low ratios directly as paired singular products s_j/s_{m,j}, keeping all exact zeros. This avoids heavy conditioning and rare Gaussian weights from near-zero modes. At a genuine singular field with net index in 4Z, quaternionic chirality implies at least four forced/accidental kernel directions; a neutral two-row numerator vanishes there by exact saturation (never infer exact zero from a floating near-zero alone). For higher charged/saturated words, the zero determinant factor cannot be multiplied by a singular inverse: compute the low block by exterior expansion/skew minors, high-block determinant ratio and high normalized contractions, sum all source allocations with actual Grassmann signs, and subtract the exact centered contact polynomial. Keep orientation and low-mode errors explicit. This offers a singular-safe production path, not implemented; numerical rank certification and high/low mode matching are still required. Efficient determinant sampling at positive mass does not prove a massless source estimate.

The physical numerator uses fixed normalized K/J/O/U, actual separated Ward shell and full finite B defect, with compatible cutoff-first and volume limits. Root's cubic-rest invariant projector for archived bare K–S has passed an independent convention inspection (gamma basis, C inverse, chirality, spinor tensor, field-order contraction and invariant pairing); useful finite variance reduction, not fitted J. No discrepancy with one loop or genuine zero-net-index NP correction established yet.

## 7. Intermediate m=.8 replay on 4^4 with overdispersed holonomy and snapshots

`pilot_overlap_sparse_positive_bridge_v2.py` raises p automatically until the exact-real binomial scalar tail is at most 1e-14 on its enlarged bracket, and supports non-pickle U,V,φ snapshot arrays. Run:

    python3 -I -B -W error pilot_overlap_sparse_positive_bridge_v2.py --shape 4,4,4,4 --mass .8 --steps 1500 --blocks 8 --overdisperse .37 --archive-prefix pilot_bridge_4444_m08_seed

For seed 361 start near identity; seed913 starts at constant commuting flat base holonomies U_mu=exp(i .37(mu+1)/4 σ3), plus independent tiny-link perturbations. This is an overdispersed physical gauge direction, not merely a different random seed; each flat toron has identity plaquettes, and four perturbations of norm≤.00017 keep the initial corrected plaquettes in strict support. Both starts use independent φ and local proposals. At m=.8, q=.36000000000101023, p=31, exact-real A perturbation1.03815e−14, binomial relative bound9.89692e−15, and stationary gauge-model ideal TV bound4.28612e−11. Same important caveats on floating and chain equilibration.

Actual run two chains ×8 whole blocks ×1500 gauge-only moves =24,000 proposals, 16/16 whole-gauge blocks accepted, 15/16 φ pCN updates accepted. Lazy degrees 2–5 (some gauge degrees2, all within ≤5) out of declared31. Minimum reported decision margin .00044281; max imaginary quadratic norm2.73e−15; actual max plaquette chord≤.004324<1/120. Runtime29.46s and31.88s. Save accepted U,V,φ after every block. Plaquette means begin ~.99999963 and drift to ~.99999836, .99999844 in the two chains. Descriptive lag-one Pearson correlations .99680/.99686 from the eight observations (dominated by secular drift; not an autocorrelation-time estimate). Across the eight marks, means .999998891260/.999998889311 and descriptive SD4.59e−7/4.18e−7; apparent proximity of plaquette means is misleading.

A stronger gauge-invariant **nonmixing** diagnostic: average traced fundamental holonomy in each direction along lattice torus cycles at fixed transverse position. At first recorded block seed361 traces≈[.99999963,.99999968,.99999955,.99999967]; last≈[.99999802,.99999822,.99999770,.99999806]. Seed913 first≈[.93233961,.73845654,.44466706,.09055222]; last≈[.93233269,.73857443,.44470584,.09043950]. Thus the overdispersed holonomy modes remain essentially at their initial disparate values even though all gauge blocks passed and plaquettes look alike. This is concrete evidence of severe non-equilibration, not an acceptable confidence interval or a statement of physical holonomy prevalence. Need coordinated gauge moves/multiscale updates for these slow modes and a valid ergodicity/uncertainty procedure.

SHA256:
- `pilot_overlap_sparse_positive_bridge_v2.py` `bd2a62d3f57f23b8616497cdb07a199589ceb85d2df5ac9103e45e8a0c3e1f3c`
- `pilot_overlap_sparse_positive_bridge_4444_m08.jsonl` `783c68090a609d4bc4f6ece413bc0f5b9475c7b42649433fcdf4382414b1a49e`
- `pilot_bridge_4444_m08_seed361.npz` `449b69ac330ef8ca014d320a7560cd24db1bee3ad9961ccb20e2552cd6285224`
- `pilot_bridge_4444_m08_seed913.npz` `8e36eef1c096890ec24165aafa774fde811763d0d1146ca35d5196ce22e6d381`

Each archive stores all eight U and auxiliary V arrays, complex φ, integer keys, shape, mass, beta, seed, and initial holonomy angle; no pickle. This is positive-mass approximate-target data for reconstruction/development, not physical κ measurement.

## 8. Actual dense 2³×6 determinant-ratio and low-mode saturation validation

`check_overlap_mass_ladder_low_modes.py` uses the first actual accepted archive fixture in `pilot_overlap_2226_v2.npz`, regenerating its true all-AP 576-dimensional D. Its minimum singular value is >.9. For the conditional Gaussian ratio (2) diagonalize the common A_m and draw independent exponential(1) coordinate magnitudes squared (the exact complex Gaussian law, not a gauge sampler). 60,000 independent conditional draws per rung; report normalized weight mean/variance against exact determinant ratio and second moment. Actual dense positive and zero-mass log Pf ratios agree with eigenbasis formula within 1e−10. Results:

| a,b masses | exact relative variance | simulated normalized mean | simulated normalized variance | mean standardized deviation |
|--|--:|--:|--:|--:|
|.75,.8|.00181242|.99988781|.00180708|−.646|
|.4,.5|.00266379|1.00006226|.00268509|.295|
|0,.1|.0000344348|1.00003842|.0000349175|1.604|

These are iid **conditional** Gaussian arithmetic checks at a single actual gauge field, not gauge-measure sampling or a physical massless expectation.

More strongly, take an actual singular flat toron on 2³×6 with all AP signs: U_mu=exp(−iπσ3/(2 L_mu)), L_mu the respective period lengths. All plaquettes identity. Adjoint weights ±2 shift the momenta by ∓π/L_mu, canceling one AP momentum in all four directions for each charged color. Exactly two charged covariant p=0 modes each have four spin slots: eight exact accidental kernel coordinates; neutral color has no p=0, no other shifted momentum has all components zero. Therefore analytic kernel dimension8 and signed index0. Numerical dense check H gap≈1, max kernel eigenvalue of D†D1.36e−15, min nonzero D singular≈.5. No numerical guess of true zero rank: the flat-toron momentum argument supplies it.

Choose orthonormal columns V0 of kernel and V1 complement; Q=(V0,V1), fixed orientation det Q. Since A=C D skew and AV0=0, its congruence splits 0⊕V1^T A V1. Pick eight coordinate rows R with nonsingular R V0 by pivoted QR. Ordered eight-row Berezin coefficient then exactly

    N_R=(det Q)^−1 det(R V0) Pf(V1^T A V1).

Only all eight low-mode exterior slots survive; high-mode contraction terms with fewer low slots vanish. This explicit split has original orientation, checked independently against direct full bordered Pfaffian. Dense result raw coefficient ≈7.98174850654e−13 (imag2.38e−27); relative split–border discrepancy1.12e−13. Swap two selected rows, coefficient sign reverses. A six-row insertion is zero analytically (eight unsaturated kernel slots); numerical six/eight ratio1.54e−14. The fine centered contact subtraction from an eight-row word has lower degrees and hence vanishes analytically in this fixture (no assertion of that for arbitrary nonminimal higher words). At m_b=.8, Pf(CD_m)≈.010924007135; high positive Pf product times m_b^(8/2) reproduces it, and |N_R/Pf_m|≈7.30661231529e−11, finite without division by zero. This is the exact type of low-exterior/high-Pf split needed to avoid losing saturated sources in the terminal massless estimator.

On the 568-dimensional high subspace alone, a=.0,b=.1 gives exact log determinant ratio−.1907767120 and relative variance .0008921406. 60,000 conditional Gaussian trials yield normalized mean1.00004248, variance .0008914894, standardized mean deviation .348. This verifies a positive bounded high-mode estimator to exact zero mass on an actual gauge background with eight analytic zero modes, keeping the low saturation separately. It does NOT integrate this (measure-zero) flat toron over Haar; no assertion of positive event weight, no physical coefficient. The next challenge is certified low-mode identification and stable near-kernel exterior polynomial evaluation across actual sampled configurations, not just exact flat toron.

SHA256:
- `check_overlap_mass_ladder_low_modes.py` `cc1f85292cd5826c60b818a3ead292a7b39d3027070a2bbb1efdc2bc7ad38bc7`
- `check_overlap_mass_ladder_low_modes.jsonl` `d83522f21af70d7e96d0f2c864dd38d84c021989456e323468be444c25c502b0`
