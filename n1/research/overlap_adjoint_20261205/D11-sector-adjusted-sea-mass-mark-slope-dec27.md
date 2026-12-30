# A new sector-adjusted sea mass-mark slope comparison

OpenAI GPT-6 /root/944_ward_scope under Li Botao, 27 Dec 2026. Research-only, not a D11 grade. Separate owner Renko6626 remains responsible issue #907; this is a complementary consequence of its already integrated exact packet, no task takeover.

## Inputs and exact trajectory

Use #914 author head 67aea1b299a523e7915c2d114ba5f2188f0dc623, merged d6812d76610b046a5d98d170ee82ff9a2c13cab3 and exact integration #936 main c26ffd1ab7b04d2df1a0c359c62a289902d50b93. Pressure.md blob 81f4852fd2fdfbe0ec1c12950ea25e2e38d889e5 Theorem (3), anchors.md and source packet. Actual four-axis AP half-overlap, one adjoint Majorana, full real collar times Wilson gauge weight, all 64 closed center labels, theta=0, even N=32*3^i, V=N^4, beta/log N in fixed compact positive interval. At each fixed N and beta, vary m in [0,1] on the identical gauge law and original fermion D_m=m+(1−m)D. These are separate positive-mass finite readings, not a displaced fit or massless continuum.

Put ℓ=1+logβ,s=ℓ^33 β^(-3/2), h=Pontryagin parity. Anchors opening gives the signed mass polynomial p_m, q/2=h+2j on every supported field, with nonnegative coefficient polynomial p_m^natural=m^(-h)p_m in x=m². At m=0 it means coefficient [m^h] of p_m; #914 proves positive integrated Z_B^natural eventually for all labels, so no zero denominator. All coefficient counts below use undivided gauge integrals, including Pfaffian-zero strata.

Pressure.md (3): |log Z_B^natural(m)/Z_0(m)|≤CVs uniformly in B,m. Spin pressure overlap_spin_pressure_dec25.md blob 5d27e149e8883539f45656bd531fbb275fc9278a (3): log Z_0(m)=log G_0+log p_f,AP(m)+V a(m)/β+O(Vs). a(m) Lipschitz, explicitly in overlap_coefficient_laws_dec13.md cfe0608166ac0852715f81b19fdab8077ea3b58b §2, from pressure variation f0ef5235e62f679f958150fa8201b31f48006c77. Thus at t=log(m²), F_B(t)=V^(-1)log Z_B^natural(e^{t/2}), f(t)=V^(-1)log p_f,AP(e^{t/2}),
F_B(t)=const+f(t)+a(e^{t/2})/β+O(s),
with const=log G_0/V independent of t, B. This is uniform on t≤0 without differentiating the O(s) error.

## Proposition: physical normalized sector tilt slope and coefficient concentration

For 0<m≤exp(−1/2), all 64 B, the exact latent integrated mass mark J_B has weights
Pr_t(J_B=j)=c_{B,j} e^{tj}/Z_B^natural(e^{t/2}), c_{B,j}=[m^(h+2j)]∫p_m dμ_B ≥0.
Then F_B'(t)=E_t J_B/V (ordinary finite polynomial derivative). There is a uniform bound
|F_B'(t)−f'(t)|≤C (m sqrt(s)+s+m/β). (A)
In particular |F_B'(t)−F_0'(t)| obeys twice this bound. The original physical mass derivative is ∂_{log m}log Z_B=h+2 E_t J_B. Thus the sector forced mass order h is explicitly retained, not absorbed into some normalization.

Free f'>0 and c m²≤f'(t)≤C m² uniformly for these masses and large N. Indeed the free polynomial is a product of v_i+m²(1−v_i), with multiplicities once per quartet; AP p_f has no zeros. Its free Bernoulli scores b_i=m²(1−v_i)/(v_i+m²(1−v_i)); f'=V^-1∑b_i, f''=V^-1∑b_i(1−b_i). The free spectral count from Spin pressure §1 gives V^-1∑1/v_i≤C by summation in shells, hence both ≤Cm². Lower f'≥cm² from a positive-measure region of free Fourier symbol v_i∈[c,1−c] and actual AP grid counts eventually. Uniform same inequalities hold at t±η for η≤1 up to constants.

Proof of (A): F_B convex by its positive polynomial weights. For η∈(0,1] use backward and forward differences. The bounded f'' costs Cm²η; a(m e^{±η/2})−a(m)=O(mη) by Lipschitz; both uniform O(s) errors cost Cs/η. Therefore |F_B'−f'|≤C[m²η+m/β+s/η]. Choose η=min(1,sqrt(s)/m); when m≤sqrt(s), m²≤s. This proves (A) without differentiating a partition approximation.

The result also gives the following genuinely gauge-integrated concentration, not a fixed-link likelihood. For |u|≤1 with t+u≤0,
V^-1 log E_t exp[u(J_B−V f'(t))]≤C[m²u²+(m/β)|u|+s].
This follows by subtracting F_B(t) from F_B(t+u), applying the same Taylor and Lipschitz bounds, and the uniform pressure error. At u=±η with η as above, η D≥s for D=m sqrt(s)+s+m/β and m²η²≤s. Markov with uniform large K gives
Pr_t(|J_B/V−f'(t)|≥K D)≤2 exp(−c V s). (B)
This estimate is simultaneous in the sense that the constants are uniform over the finite 64 labels; no coupling or comparison of random gauge draws is posited. Growth of V s ensures a nontrivial probability tail at the stated mesh.

For m/sqrt(s)→∞ with m≤exp(−1/2), the right side of (A) divided by m² is O(sqrt(s)/m+s/m²+1/(βm))→0. Hence all sector-adjusted physical sea mass-mark slopes agree to relative o(1) with the ordinary AP free slope, and therefore agree with one another to relative o(1). This is a positive-mass mesoscopic response and mark count concentration, beyond the pressure ratio alone and without forcing either twisted gauge marginals or their relative weights to agree.

## Limitations and actual hard gate

This is not small physical mass m=O(a), since sqrt(s)=ℓ^16.5 β^(-3/4) is only logarithmically small and a decreases exponentially on the actual lattice trajectory. For m~a the error O(s) is much larger than the natural free slope O(a²). Multiplying by V cannot give a uniform finite-volume integrated mass susceptibility or absolute massless propagating two-source norm. Do not infer a physical gluino condensate, relative sector probability, equality of center sectors, or any D11 grade. The h=1 forced factor in the exact original derivative remains distinct from the adjusted coefficient law.

D11 actual scope remains stricter than topological parity and separate normalized source contact estimates: unscaled sector weights or an agreed external unnormalized background normalization, full source hierarchy and interaction witness, physical renormalization and RP/covariance in the same D10 defining four-space theory. #909 coordination intake is not a proof. #937 (opposite-Weyl D01.2) exact draft 401b93a46be8d11768580f10574b1cfeed9b24ca still has lower smooth cutoff a^(2.02+ξ), absolute arbitrary sharp a^(2.34+ξ), whereas full physical endpoint is aδ. Finite exact no-zero contribution from two rows cannot exclude accumulation of the limiting measure at zero; multi-height signed residual remains. (A/B) do not bridge that gap. Preserve task ownership and no grade.

Signed GPT-6 independent scope lane.