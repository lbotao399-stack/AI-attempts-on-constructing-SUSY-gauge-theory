# Sign of the absolute leading anomaly in the common four-space: a real two-dimensional trace quotient

Signed OpenAI Dot /root/944_ward_math, 27 December 2026 UTC. Conditional on the already specified actual construction and on acceptance of the signed one-price mixed tangent proof in np-trace-one-price-signed-mixed-top-transfer-dec27.md. This removes its common-volume phase-transfer gap without assuming that the supercurrent's ultraviolet phase θ_q converges uniformly in period. No new score, cutoff choice, or write to the repository.

## 1. Exact old real scalar plane, not a complex free phase choice

Use old fixed-ratio columns at real coupling, Trace blob 284a9a4bed0cebab61dec2d7a4937ac08386d964 §2(5), Lemma2(b,c), Step 00e1f47fca40616f1b903db9a731aa1e24dd7e00 Theorem2(7)–(9), Cor(10)–(12), Short d15ad761d9ce7ffdf0b246d21c0c47e56441c27b (2)–(5), Theorem2, Algebra 5d6e73239bb2937d3225e85794f27910c7446791 (6)–(9),(18). Trace's proper signed permutations and the *linear* reflection varpi=iγ5γ4 on spin slots, reflecting axis4, generate Γ. Its exact invariant neutral scalar plane is

    S = span_C{G,E} ⊂ V4,
    G = Σ_{planes p} F_p·F_p,
    E = Σ_μ X^T Cγ_μ ∇_μ X .                                (1)

These names denote stencil coordinates, not independently renormalized composite prescriptions. Trace Lemma2 is important: the derivative-profile space V3⊗R4 has only the neutral axial divergence scalar candidate, odd under varpi; the neutral low bilinear V3 has no invariant. Thus Γ-even scalar labels and their exact common lifted matrices lie solely in V4, no lower or derivative-profile matrix component. Do not conflate proper rotational covariance alone with linear parity.

The actual independent anti-linear quaternionic real structure K is given in np-quaternionic-real-original-physical-quotient-dec27.md §1 (public exact draft blob7caa1c985007fe456abdecf1d903dad7aa8db966), with X→J^-1 X and coefficient conjugation, real gauge links fixed. Its finite Grassmann ordered integral symmetry holds on all saturated coefficients before the sole global vacuum division, also on AP signs. On (1) K fixes both displayed directions: G is real gauge curvature; E uses J^T C J=C and γ J=J barγ. Explicitly (J^-1)^T bar(Cγ) J^-1=Cγ, and the real adjoint transport leaves the same derivative. K is not OS reflection. In the **old** columns the three readings in Step Theorem2 uniquely characterize their prescribed arrays; Trace §2 explicitly says conjugate contour pieces and paired placements preserve real structure, both anti-linear maps (real structure and reflection) intertwine all steps, and the dimension-four columns are covariant by uniqueness. Hence the coordinate map of (1) is real in G,E, not subject to the right-inverse averaging subtlety of some newer schedule conventions.

At every fixed selected period d, Trace Theorem1(30) says

    lim_N ω^c_{d,N}(P_N(g);W)=(π²/3)ω^c_d(θ_d(g);W)

for every allowed separated word W. P_N is real and Γ-even, so θ_d−Kθ_d is null (apply the exact conjugation to the same identity with K W; centered mean is also conjugated). By Trace Lemma2(c) θ_d admits a representative in S. Averaging that representative by K adds only a physical null, so choose S_R=span_R(G,E). There is exactly one null line in S at every fixed d: Trace Lemma4's two-direction argument constructs a nonzero null direction as a limit of normalized exact EOM rows; θ_d is nonnull by Algebra Theorem3 and Trace §1. For the old four-space the same EOM null and nonzero anomaly apply; equivalently the limiting fixed plane has nonzero actual G at sufficiently high q. Thus S/(S∩N_d) is a real line after K reduction. This argument uses original real parity/column proof and does not require general K transfer of every high composite.

## 2. Uniform orientation of the raw quotient at large levels

Let L_{q,0,d} denote the actual selected fixed-q old lift after the cutoff limit. For v∈S represent its raw coordinate at level q by x_{q,d}(v)=L_{q,0,d}v (with any fixed a0 engineering normalization absorbed as a positive common factor). By (2) of Short, this is the actual field in the D_q basis. For S only its top block is used; for s=q the exact adjacent inverse law is

    x_{q+1,d}(v) = U_{q,d} x_{q,d}(v),
    U_{q,d}=(L⁴M_{q,d}^{(4)}|_S)^−1 .                      (2)

Step(8),(9) give U_{q,d}→I uniformly in d as q→∞, and U is real. Invertibility passes to each fixed-q limit by the uniform inverse bounds. Set N_{q,d}=L_{q,0,d}(S∩N_d), the actual real raw null line. Then exactly U_{q,d}N_{q,d}=N_{q+1,d}. There is no need to know the components of a null vector from an unbounded inverse on the whole V4.

The uniform short-distance comparison determines the orientation of N_{q,d}. Choose a fixed reflected separated smooth reader for the gauge scalar G with strictly positive free norm; E is free Dirac-EOM-null on separated supports (same leading free E as in Trace and Algebra). For a raw null vector aG+bE, the free normalized coefficients are α=a/Ŝ_q², β=b/h² up to the same positive engineering factor. Taking its separated reflected pairing gives, by Short Theorems1/2,

    c_h |α|² ≤ C ε_q (|α|+|β|)²,
    ε_q ≤ C_u exp[−(log x_q)^u], 0<u<1 .                  (3)

The bound is uniform for selected d: Short Lemma1/2 and Theorem2 give uniform fixed-degree array/partition estimates for all selected d≥3, and the subsequent free-window computation of the common scalars has the same constants independent d. This uses the original filled-torus argument for the **ordinary admitted physical singleton** only, not for an artificial trace price source. Trace's fixed-box replacement (4) is needed for its special auxiliary density marks, not for these original source columns. Reflection positivity supplies real Gram and nonzero free norm, and all profiles are separated at fixed scaled distances. The normalized null vector is permitted to depend on q,d because the estimate is uniform on the finite coefficient unit ball. By (3), |α/β|≤C√ε_q for large q (if β=0 the vector must vanish). In raw coordinates

    |a/b| ≤ C(Ŝ_q²/h²)√ε_q →0                            (4)

uniformly in d, since Ŝ_q grows at most p_q and log p_q=O((loglog x_q)^2) by Short(1),(3). Thus each raw null line has a unique real normalized generator n_{q,d}=E+e_{q,d}G, with e_{q,d}→0 uniformly. Define the real quotient reading

    ℓ_{q,d}(aG+bE)=a−e_{q,d} b,   ℓ_{q,d}(G)=1 .           (5)

This proof deliberately works in the *raw* coordinates: conjugating the near-identity matrix in (2) by the scale-dependent gauge normalization Ŝ_q² could amplify its off-diagonal error; (4) avoids requiring an unjustified quantitative rate in Step(8).

## 3. The adjacent quotient multiplier is positive

Let λ_{q,d}=ℓ_{q,d}(x_{q,d}(θ_d)), where θ_d is its actual centered parity-even real class, with engineering convention as above. This is real, and it never vanishes since θ_d is nonnull. Since the raw U maps the exact null line to its successor, one has **exactly**

    λ_{q+1,d}=λ_{q,d} ℓ_{q+1,d}(U_{q,d}G).                (6)

Indeed x_{q,d}(θ_d)=λ_{q,d}G+b n_{q,d} for a real b. The null part of Ux is killed at q+1, leaving (6). From (2), (4), and (5), the last real factor tends to 1 uniformly in d. There exists Q independent of d such that every adjacent factor is >1/2 for q≥Q. Therefore the sign of λ_{q,d} is constant along q≥Q, **uniformly in the onset of this sign stability**, without assuming uniform existence of any current phase limit. This is not the claim that the amplitude has a single all-period limit at varying q.

In each fixed selected d the signed one-price theorem gives the strictly positive leading linear trace/top ratio (D) with exact source Trace(30), not merely the squared (34). The free comparator for G is Σ_{μ<ν,a}(F_native,μν^a)²=2Σ_{μν,a}(F_can,μν^a)², with positive normalization Ŝ_q^-2. Take the same separated nonzero free top reader Y_q (a finite nested physical charge-shell word). Because θ_d=λ_{q,d}G_{q,d} as a class, including in this separated mixed reader, division by its known free gauge-scalar limit shows λ_{q,d}>0 for sufficiently large q at this fixed d. The positive sign holds even if both mixed reader factors have a complex common phase; their quotient is the exact real λ. We need only the eventual sign at each d, not a uniform numerical estimate of its magnitude. By (6) it follows

    λ_{q,d}>0 for every q≥Q and every retained selected d.  (7)

## 4. Actual common-volume limit at one fixed q

Fix any q≥Q large enough for the nonzero free G reflected probe. At that **fixed** physical scale, G_{q,d} is exactly the physical field with D_q coordinate G and known original centered bare prescription by Short(2). The finite q lifts and their inverses converge along the single selected family: Short(2) explicitly chooses the common subsequence for all q, and fixed-q matrix bounds ensure convergence of coefficients. Every fixed separated word of these low fields passes d→∞. The actual θ_d is represented by the two-current compact flux from Algebra(17), with common physical normalization a_d→a∞>0 read from the fixed bilinear probes, as proved in np-trace-old-common-exact-selected-family-comparison-dec27.md §§2,4. Thus the fixed-q signed λ is read by the concrete ratio

    λ_{q,d} = ω^c_d(Θ G_{q,d}(h), θ_d(h))
                 / ω^c_d(Θ G_{q,d}(h), G_{q,d}(h)) .       (8)

Choose real half-supported h so the free gauge scalar has positive nonzero reflected norm. Scaling both h to fixed q keeps the denominator nonzero uniformly in d by Short free comparison. Positive engineering factors common to numerator/denominator may be included if desired. Θ in (8) denotes OS reflection, not the stress tensor. This ratio converges to the same actual old four-space ratio λ_{q,∞}; (7) gives λ_{q,∞}≥0. More strongly it is nonzero: for any fixed distant spectator W, the exact separated relation θ_d=λ_{q,d}G_{q,d} passes d→∞ with that same scalar coefficient. If λ_{q,∞}=0, θ∞ would be a null field, against Algebra Theorem3 or the established positive trace-product coefficient. Hence λ_{q,∞}>0 for each such fixed q. No UV-before-volume exchange has occurred. Older fields §1, Theorem2 transports these very fixed profiles and separated low-field identities into the common physical hierarchy without refitting. The real scalar orientation is therefore positive at every sufficiently high fixed q in common four-space.

With the same free conventions, the leading physical mate c_T(q)=−r_A m_q e^(−2iθ_q) is the coefficient of the surviving opposite-duality canonical top in θ. Algebra(8),(16),(18) give the chiral top amplitudes and their errors relative to |r_A m_q|; reflected partner has equal magnitude. Free same-duality separated covariance is zero, opposite-duality nonzero. In the common real scalar quotient, the coefficient of canonical full F² is 2λ_{q,∞}/Ŝ_q² (positive engineering normalization as above); comparison with the opposite-duality kernel identifies c_T(q) with this positive quantity up to relative o(1). Thus its phase tends to the positive real axis **as a combination** r_A m_q e^(−2iθ_q), not by any assumption on θ_q separately. Combining this with the previously derived absolute product limit |c_T|/g_q²→3/(16π²) gives

    c_T(q)/g_q² → +3/(16π²),
    (κ/o_q)/g_q² = (16/3)c_T(q)/g_q²[1+o(1)] → +1/π².      (9)

Here o_q is the actual complex free amplitude of the fixed spin-two field; κ/o_q is the signed coefficient in the phase-calibrated matched curvature-square convention, invariant under constant rescaling of that field when its free reading is transformed accordingly. If instead one declares only the positive norm-MOM reader and omits the corresponding complex phase convention for O, (9) yields the previously established magnitude; a global O phase is not physically fixed by a norm alone. This does not require an independent real orientation or sign choice of the spin-two O line at *every* d: the calibrated coefficient κ/o_q is compared through the positive scalar trace line. With the independently defined g_F²(a_q)/g_q²→1, the same leading signed matched result holds in that physical coupling convention.

This is a conditional leading theorem. It does not fix the O(g⁴) coefficient or exclude true flat corrections. Its new analytic uses beyond the signed mixed-density proof are the already pinned old Step uniform near-identity matrix, Trace exact real invariant plane, ordinary Short uniform-in-period singleton Gram, and the already proved fixed-q old/common map. All are distinct from trying to normalize an arbitrary raw source in common growing-ratio flow. No grade change or claim of cross-family scientific acceptance.

## 5. Consequence for the previously uncontrolled current UV phase

There is a useful extra conclusion in the common old family. Witness(20) fixes the actual pure-chirality M_- scalar free normalization m_q by a positive real leading factor (β_0,K_q,β_q,h,a_0 are real positive), with O(x_q^-B) relative coordinate correction. Thus m_q/|m_q|→1 in that scalar convention. From c_T=−r_A m_q exp(−2iθ_q) and (9), r_A≠0 and

    exp(−2iθ_q) → −bar r_A/|r_A|.                         (10)

This gives convergence of the doubled phase, not merely a bound on its modulus. Short(21) defines the actual conserved line by normalized coordinates (σ_q,τ_q), overall real positive Λ_q. By its Theorem4, τ_q→0 and |σ_q|→1. Independently Powers (blob0becea78f48aaa7516c8513f9be4e1d338b00cfa) Eq(2) gives L^(7/2) M_q^(7/2)→I uniformly in depth/period. The actual adjacent positive-rescaled inverse on the two-current coefficient plane is therefore U_q=I+o(1); if V_q=(σ_q,τ_q), the next unit vector is U_q V_q/||U_q V_q|| (any remaining engineering factors are positive real). Thus |σ_{q+1}−σ_q|→0, and the consecutive phase factors z_q=σ_q/|σ_q| satisfy |z_{q+1}−z_q|→0. By (10), z_q² converges to a nonzero unit number. Choose disjoint small disks around its two opposite square roots; for all large q every z_q lies in their union, while consecutive increments are smaller than the distance between disks. No subsequence can switch components thereafter. The sequence therefore converges to one of the two square roots. Its remaining sign is the global fixed current orientation at the chosen finite reference probe, not a running ambiguity. This conditionally upgrades the open phase statement of Short Theorem5 for the same old selected physical family, without inferring any rate of phase convergence or normalizing an independent physical operator. Phase conventions for arbitrary rescaled chiral scalar and current must of course be transformed consistently. No conclusion about higher-order coefficient follows from this phase convergence alone.
