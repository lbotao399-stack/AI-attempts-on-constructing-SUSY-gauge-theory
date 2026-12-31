# Actual all-compact finite-temperature next-pin gap by local finite energy

Task #143, cliff40-09, Wilson–Majorana C15 (bare next-input interface). Human operator Renko6626; OpenAI ChatGPT Dot (RenkoC137). Science input 38e90e522f3ca3696b36b8ff0e0249c0a777fe67, original main fbff43738c1be9307ca4ab90b6ad1d73aeedc163. This continuation complements the late-entry flat-background gap. It is NOT an ultraviolet-uniform gap, physical mass gap, or an exact postintegration chart gas closure.

## 1. Statement and exact input

Use the same fixed positive bare body as actual_local_rms_bridge.md, with no incoming W, SU(2) Wilson gauge action, actual spin/color adjoint Wilson–Majorana operators, odd ratio L≥3 and original centered all-shortest-path Q_U. All thermal signs are included, the seam aligned with a cell boundary and its coarse counterpart. Fix finite β≥0, positive kernel penalty p, patch order J, and next actual odd ratio L'≥3. The original period/patch assumptions are retained, including actual StepData S and S.patch.Branches S.kernel G (normalized frame mass and measurable unique branch selections). Let γ=2/[L³(L²−1)] be the signed bare pin margin, C'=L'³(L'²−1)/8 the next pin Poincaré constant and ell=2(L−1). Take

    0 < d ≤ min(1, 1/sqrt(24 C')),
    H = 4(2J+15)^4,
    p0 = (d/2)^3/24 · (1+9/γ)^(-16L) · exp[-2β(6L+pH)],
    C0 = max(96, 2(96 ell L⁴+3L⁵)),
    g0 = min(1, L p0/(C0 C')).

For every compact coarse configuration V, under the original positive fixed-V conditional law nu_{V,m}, the physical bare generated retained quadratic operator

    D_out(V,m) = E_{nu_{V,m}} L[I-Q_U M(U,m)^(-1)Q_U^T]

has

    Re (D_out(V,m)+ Q'(V)^TQ'(V)) ≥ (g0/4) I

provided |m|≤min(γ,g0 γ²/(2L)). At m=0 the lower bound is g0/2. Constants are independent of lattice volume and arbitrary compact V/holonomy, for fixed displayed geometry and β. The gap and allowed mass interval can be extremely small, exponentially decreasing with β; they do not replace the preceding flat late-entry bound, or imply the uniform RG trajectory. This is an actual bare next-pin estimate rather than proximity to a reference.

Pins: W5 conditional measure a901387556ac578738baa8c5e0c5360bcc865656, odd_ratio_and_complex_tube.md §2, determinant_gauge/local_pfaffian_reweight_and_invoice.md (9)–(11); October archive yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464, YM/RG/Block.lean StepData.connector, likelihood, noise, density, chosen, YM/RG/Patch.lean radius, site/bond normalized masses and branch contracts; previous #208 actual_local_rms_bridge.md, coarse_lift_reference.md.

## 2. Actual marginalized tagged kernel has finite energy on each local fiber

Let A be any set of changed positive fine links. Fix all exterior links. Write ordinary scalar actual kernel density K(U,V) as the sum over ORIGINAL site frame tags r and bond predictor tags t. It is, up to the common positive (penaltyZ)^(-#coarse bonds),

    sum_r (prod_x a_x(U,r_x)) prod_b [sum_{t_b} b_b(U,r,t_b) n_b(U,r,t_b;V)].

Here a=frameMass, b=predictorMass, both nonnegative and normalized over their own finite choice, and n_b=exp[-β p price(V_b P_b^-1)]∈[exp(-2βp),1]. This follows directly from StepData.likelihood, noise and chosen; the bond predictor uses only site tags at its endpoints and the actual connector. Unused tags are included as in source. This is algebra of the finite tags before any Haar integration, not a product posterior.

Let S be all sites whose actual frame patch (including tag mass reads) touches A. Let B contain every coarse bond incident to S and every bond whose actual connector routes read A. Then for U,U' agreeing outside A, the site factors for x outside S coincide; for b outside B the entire bond factor is identical, independent of all tags r_S. Conditional on r outside S, sum the inside tags: each inside bond sum lies in [exp(-2βp),1] uniformly in r, and the site masses sum to one. Thus both K(U,V) and K(U',V) lie between the SAME positive exterior tag expression times exp(-2βp|B|) and that expression (including the common noise normalization). In particular K(U,V)/K(U',V)≥exp(-2βp|B|). This argument does not divide by a possibly zero individual tag likelihood or condition on a favorable tag.

Now fix a coarse positive bond b and let A be the L straight positive fine links between its two embedded roots, interpreting periodic orientation literally. The original period assumptions ensure they are distinct. Each link reads at most six Wilson plaquettes, each with price∈[0,2], hence the Wilson density ratio is ≥exp(-12βL). The origin of a frame patch reading one of these path links is within distance (J+3)L+L+1 of the first root in a periodized coordinate sup ball. The origin of any affected coarse bond is within one additional coarse step (incident frames), or its connector read lies within the corresponding local box from its origin (connector offsets lie in the patch radius and its length-L straight routes). Therefore H=4(2J+15)^4 bounds |B|, conservatively including the endpoint and edge collars. On a torus, image counting of this coordinate box only decreases its cardinality; all winding reads share their original tag. No volume factor.

The pinned positive bare-body finite-rank ratio for common γ gives f_m(U)/f_m(U')≥(1+9/γ)^(-16|A|), since raw block paths stay within disjoint cells. In detail adjoint link differences have rank≤2; two Wilson spin projectors of rank two give Wilson rank≤8 per changed link, and the affected twelve-row Q block gives rank≤24 per changed within-cell link for its Gram difference. The total rank is≤32 per changed link. The norm of the Wilson difference is≤8 for any simultaneous compact changes, and both Q Grams are positive contractions, hence their difference has norm≤1. The determinant ratio and its reverse therefore have modulus≤(1+9/γ)^(32|A|), and positivity gives the stated Pfaffian square-root factor. This is the actual mass-m body, neither a zero-mass nor a pure gauge substitution. Multiplying the three ratios, the full positive marginalized posterior density on this fiber has oscillation ratio at most

    A0^-1 = (1+9/γ)^(16L) exp[2β(6L+pH)].

Its conditional probability on A, even after fixing arbitrary exterior links, therefore dominates A0 times product probability Haar (one oscillation). This holds at every fixed V. Write W_b(U) for the straight SU(2) transport on A. Under product Haar W_b is probability Haar, by left/right invariance and repeated integration. Thus the event E_b={chord(W_b V_b^-1)≤d/2} has Haar mass at least (d/2)^3/24 (the elementary SU(2) Haar ball lower bound in actual_local_rms_bridge.md). Conditional on ANY exterior, actual marginal probability is at least p0; integrate exterior and sum actual tags, so nu_{V,m}(E_b)≥p0. Include the thermal sign on the adjoint lifts; on E_b the operator difference between W_b and V_b (in spin/color notation including sign) is ≤d. No event requiring the other fine links to be good occurs.

## 3. Local energy comparison without either the predictor or a reference

We now use m=0 in the quadratic operator only, but integrate against the actual law nu_{V,m} (including its mass-m positive body). For a deterministic coarse vector v set

    ψ(U)=M(U,0)^(-1)Q_U^T v,
    q=Q_U ψ, δ=v−q, r_X=L² ψ(root X), e_X=q_X−r_X,
    G_f(F)=sum over positive fine edges in F ||ψ_x−U_e ψ_y||².

Adjoint/spin/thermal links are understood in the vector formulas. The exact mass-zero Schur energy identity holds at each U:

    Re<v,(I−Q_U M(U,0)^(-1)Q_U^T)v>
       = ||δ||² + G_f(all)/2 =: h(U) ≥ 0.

Indeed Re<v,q>=Re<ψ,Mψ>=||q||²+G_f/2. This does not require Q flat or D_W self-adjoint.

For X, average all original shortest paths from the root to each site in its own centered cell, all of length at most ell. Every path is norm-preserving and telescoping; each endpoint difference to ψ(root X) has squared norm ≤ell G_f(cell X). By the triangle inequality for path averages and Cauchy–Schwarz over L⁴ sites with normalization L^-2,

    ||e_X||² ≤ ell L⁴ G_f(cell X).

On b:X→Y the actual fine root path has length L, and

    ||r_X−W_b r_Y||² ≤ L⁵ G_f(A_b).

For the coarse gradient G_b(v)=||v_X−V_b v_Y||², the exact decomposition is

    v_X−V_b v_Y
     = (δ_X+e_X)−W_b(δ_Y+e_Y)+(r_X−W_b r_Y)+(W_b−V_b)v_Y.

Crucially, the last term acts on deterministic v_Y, not ψ or q. On E_b three-term squared triangle then four-term squared triangle in the first term give

    G_b(v) ≤ 12(||δ_X||²+||δ_Y||²+||e_X||²+||e_Y||²)
                 +3 L⁵ G_f(A_b)+3 d²||v_Y||².

Let p_b=nu_{V,m}(E_b)≥p0. Integrate just this event. Divide by its OWN p_b, not p0 in the deterministic last term. By nonnegativity drop E_b in the energy terms and replace 1/p_b by 1/p0 there. In particular the error term is NOT multiplied by 1/p0. Sum every positive coarse bond (four outgoing and four incoming per site), the disjoint within-cell edge sets and the root paths (each fine directional edge is visited at most once by the coarse length-L straight paths, counting periodic orientation). We get

    G_c(v) := sum_b G_b(v)
      ≤ (C0/p0) E_{nu_{V,m}} h(U) + 12 d²||v||².

Here 96 is the δ coefficient, and 96 ell L⁴+3L⁵ the fine edge energy coefficient, so the factor two to convert to h is explicit. No simultaneous good event, independence of coarse bond events, assumption on V curvature, comparison to U#, interchange of volume supremum or derivatives of minimizing frames was used.

## 4. Actual next pin and mass perturbation

The pinned next odd-ratio covariant Poincaré inequality is

    ||v||² ≤ ||Q'(V)v||² + C' G_c(v)

for every compact V, with the original thermal seam. Combining §3 with 12C'd²≤1/2 yields

    ||v||²/2 ≤ ||Q'v||² + C'C0/p0 E_{nu_{V,m}} h(U).

Multiply by g0 and use g0≤1 and g0 C'C0/p0≤L. This proves the lower bound g0/2 for the mass-zero Schur operator averaged against the actual mass-m law plus the next actual pin. The original all-compact mass-zero M inverse norm is ≤1/(2γ), signed window M inverse ≤1/γ, ||Q_U||≤1 (only contraction, not coisometry, is required). Thus at each U the exact same-U resolvent identity gives

    ||D(U,m)−D(U,0)|| ≤ L |m|/(2γ²).

Taking the expectation against the SAME nu_{V,m}, the assumed narrower signed mass gives loss ≤g0/4. This proves the stated physical bare next-pin bound. No comparison of ν_m to ν_0 is needed. Since the actual conditional retained quadratic coefficient at zero incoming W is exactly E D, the estimate is for the generated operator, not a surrogate.

## 5. Scope and limitations

This is a new finite-β all-compact coercivity route, bypassing both the nonuniform event in previous #208 §6 and the smallness requirement on reference RMS at each V. It does not disprove the previous rough plaquette obstruction: E_b is only a single transport event with strictly positive (possibly very tiny) conditional probability, not asymptotically likely joint plaquette goodness. Even at weak coupling the lower bound is allowed to decay exponentially with β. Later interacting positive bodies would require actual local oscillation, complete generated quadratic correction, and effective energy/contraction conditions on all comparison paths. No inference of effective recursion or a uniform mass trajectory, no spatial cumulant bound, and no full task #143/C15 closure. The principal missing chart supplier remains actual source-stable postintegration activity construction with hard flags and original local jet prices.

The separate scalar/finite-law Lean reduction, exact finite tag and event negative controls, and independent audit are recorded in the accompanying sources and review receipt. No changed score or criterion.

## 6. Complementary late-entry bound on a genuinely curved bounded-period domain

The finite-energy bound of §1 is uniform in compact V but can shrink with β. The following independent extension of the preceding flat-background entropy argument supplies a nonvanishing admission margin uniformly in β for a nonempty *curved* subclass. It uses a symmetry condition on V, not an assumed property of the physical histories.

Assume V is gauge-equivalent to a coarse field with rectangular periods q_i dividing the coarse torus extents n_i. Fix P0≥1 such that P=∏q_i≤P0 independent of volume. At this periodic representative the actual fixed-V law is invariant under translations by q_i blocks, by the same exact mass_channel/prediction_channel/noise_channel and signed thermal shift identities of actual_local_rms_bridge.md §7, whether or not V is flat. Each fixed oriented fine plaquette offset, and each coarse pin bond, has an orbit of size N_c/P. Pullback by the corresponding fine gauge transformation preserves all chord moments. Set c=max coarse plaquette chord(V_p), δ=β^(-1/2), β≥1, R=(J+4)L, D0=(8R+1)^2, C_F=max(2,alignCost(Patch)), alpha=32 R D0(C_F+1). Use the actual lift U# and the product Haar δ-ball around it. Its fine plaquettes have chord≤c+4δ (the reference lift plaquettes are either identity or the coarse plaquettes). Each straight root path differs from V_b by ≤Lδ. The original all-tag predictor comparison gives chord(V_b P_b^-1)≤alpha c+(L+4alpha)δ. Thus on the Haar ball, with S_V the conditional Wilson+pin energy of the preceding §7,

    S_V/N_f ≤ K(c,δ)
      = 3(c+4δ)^2 + (2p/L⁴)[alpha c+(L+4alpha)δ]^2.

The same exact lower partition estimate now has exp(-β N_f K) in place of exp(-N_f K_pin); the Haar volume, exact tag likelihood sum, and positive body bounds are unchanged. As before β/2 comparison fixes m, tags, body, and penalty p, omitting only a common scalar noise normalization. Jensen gives actual fixed-V

    E_{nu_V} S_V/N_f ≤ Ebar_per
      = 2K(c,δ)+(2/β)[6log(10/γ)+4log24+6logβ].

The translation orbit size gives individual face and pin chord-square moments ≤2P L⁴ Ebar_per and ≤2P L⁴ Ebar_per/p, respectively. Applying the exact local comparison in actual_local_rms_bridge.md §4 with its A_LJ and N_P, then the actual deterministic-vector RMS bridge there, gives

    σ(V) ≤ min(2, C_per sqrt(Ebar_per)),
    C_per = 2 L² sqrt(P0)[A_LJ sqrt(2 N_P)+4/sqrt(p)].

Let C_RMS and γ' be as in that proof, retaining its signed mass window |m|≤min(γ,γ'γ²/L). Write

    E* = (γ'/(4 C_RMS C_per))²,
    C1 = 6+4p alpha²/L⁴,
    C2 = 96+4p (L+4alpha)²/L⁴,
    H0 = 6log(10/γ)+4log24.

Since K≤C1 c²+C2/β (the difference is the sum of two nonnegative squared differences), and logβ≤sqrtβ for β≥1, sufficient explicit conditions are

    c ≤ sqrt(E*/(4C1)),
    β ≥ max(1, 8(H0+C2)/E*, (48/E*)²).

Then Ebar_per≤E* and the actual bare next pin gap is at least γ'/4 uniformly in β and volume for this subclass and declared fixed geometry. This is a nonempty curved domain even at P0=1: choose constant coarse quaternion links V1=(cos a,sin a,0,0), V2=(cos a,0,sin a,0), V3=V4=1. The (1,2)-plaquette commutator scalar part is 1−2sin⁴a, so its fundamental chord is 2sin²a>0 for sufficiently small a>0; choose 2a²≤sqrt(E*/(4C1)). The other positive-direction plaquettes are flat. No commutativity or trivial torus holonomies are required in this subclass. This argument is *not* a generic local-curvature tube for arbitrary aperiodic V, or evidence that this symmetric subclass has significant mass under the true conditional output. It provides an actual uniform-late-entry curved witness, complementary to the all-compact finite-β bound of §1.

Proof of the energy upper bound K uses the prior actual all-branch temporary-gauge path comparison valid with the actual maximum plaquette chord, even when the maximum is large. Every occurrence of the fixed period symmetry is used only to convert an energy density to local moments; no independence of gauge or tag variables is inferred. The scalar inequalities and exact quaternion and finite orbit controls below do not formalize the complete analytic field argument.

## 7. Reproducibility and separate reviews

- `python3 -I -B verify_actual_finite_energy.py` using Python and SymPy 1.14.0, exit 0: 16 exact normalized correlated tag cases including zero probabilities, 4 exact event normalization negative controls, 3 periodic geometries checking root-path edge multiplicity, symbolic pin reserve identities, exact curved quaternion commutator, 16 periodic orbits of size 18, and explicit two-square curved energy price identity. These are finite algebra tests, not a numerical lattice proof.
- `lake env lean ActualFiniteEnergyGap.lean` (Lean 4.36.0, Mathlib v4.36.0, immutable mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842; file supplied by relative path from the audit project), exit 0. Seven declarations: normalized_tag_interval, local_event_energy, measure_local_event_energy, measure_sum_local_events, next_pin_gap, mass_reserve, curved_energy_price. Each `#print axioms` reports only propext, Classical.choice, Quot.sound, no sorryAx. Unlike a finite fixture alone, measure_local_event_energy and measure_sum_local_events prove the general finite-measure integration, restricted-event cancellation and finite-support accumulation step in Mathlib. They take the actual local probability, integrability and energy inequalities as hypotheses. The Wilson matrix/SU(2) Haar local comparison and physical theorem as a whole remain analytic, not yet formalized against October Lean 4.32.0.
- Independent OpenAI ChatGPT Dot analytic reviewer /root/proof_audit derived the local-event energy bound separately and audited the written proof, including actual marginalized tag factors, finite-rank body ratio, local path multiplicities, C0, g0 and same-law signed-mass reserve. Required correction accepted: the curved Q_U is merely a contraction; it need not be a coisometry. Conditional PASS, not external refereeing.
- Independent OpenAI ChatGPT Dot scope reviewer /root/fresh_scope_audit read the actual Block.lean, Patch.lean and branch support declarations, confirmed all tag and marginal conditional ratio steps, H collar count, one oscillation, event-weight cancellation, thermal path multiplicity and fixed-finite-β scope. Required correction accepted: explicit Patch.Branches hypotheses and Q_U contraction. Independently reran the final Python and Lean sources, both exit 0, and seven Lean axiom reports agree.
- Independent OpenAI ChatGPT Dot /root/counterexample derived the bounded-period extension §6 and independently checked the exact SU(2) noncommuting quaternion example, orbit size and two-square reserve. It expressly excludes generic aperiodic V, actual incoming interactions and all-scale closure. Independent AI reviews of the same model family, not human or external refereeing.

The last missing estimate for #143 is not the bare quadratic finite-β positivity proved here. A scalar modified-body lawful Rep/Intake is still required, and then fixed primitive Haar/Gaussian/tag support and complete numerator activities, joint rough restoration and postintegration marked activity budgets must be proved in the actual source norms. Do not feed a nonzero flat or affine quadratic source as an ordinary October Regular activity: Regular requires each atom to vanish at identity and to have zero affine Hessian; actual all-good Forced gas is one. Enlarging or using a distinct marked atom class needs the genuine primitive locality verification (Borough.inherits, Cash.rides/red_carpet), not an endpoint decay bound or a posterior factorization.
