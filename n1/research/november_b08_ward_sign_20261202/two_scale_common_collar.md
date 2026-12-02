# A common small-field collar for the first two actual ratio-three Wilson–Majorana steps

Task cliff40-16, Issue #150; B08/C15/C16 remain open. Original compact SU(2) links, adjoint Wilson r=1 gluino, periodic space and antiperiodic time. Fine lattice side N=9n with n≥2, intermediate side N/3, output side N/9. The two stages use their actual centered fermion averages with the gauge field of that stage, not two averages along a single fine field. The initial bare chart has |m|≤1/839808, β≥1; the two bare-normalized gauge noise penalties obey k_i∈[k_-,k_+] with 0<k_-≤k_+<∞ and enter as β k_i. Both original StepData patches are required to satisfy their `Branches` hypotheses (uniqueness on the minimizing branches and nonempty admissible fallback) as in the source; this is not a construction of new tag kernels. These are chart conditions on the actual trial knobs, not predictions of their shooting solution.

Pinned motivation: [November QCD tune, lines 42–62](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Tuner/Shoot.lean#L42-L62) obtains a terminal interior fiber only after constructing an admitted chart; an excluded parameter has a wall in the extended terminal map. [QCD actual iteration](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Glass/Slide.lean#L49-L84) provides chart costs and preserves previous step laws along each surviving parameter. Its formal quadratic coordinate is not our separated physical Ward scalar. The actual Wilson projected maps below are defined by [ROUTE §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cfdabc5d342474f46eaf425c24367afaa7c2d2e3/n1/research/october_recovery_20261125/ROUTE.md), [the physical kernel](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md) and the [original tagged gauge kernel](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Block.lean#L19-L71). In particular the gauge noise kernel is not a delta constraint on the adjoint product of three fine links.

## 1. A linked-field gap is not a pointwise two-step gap

Write Q=Q_1(U) for the raw first normalized block average, R(U) for the second raw average evaluated on three-link straight products T(U) of the fine links, and R'=Q_2(V) for the actual second average on the independent intermediate gauge field V. The physical mean in each kernel is Q_i/√3; its independent contact is I/3. All transposes act on the spin-trivial real averages. The actual first Wilson fast matrix and its Schur output at fixed fine U are

    A=D_W(m;U)+QᵀQ,       D₁(U)=3I−3Q A⁻¹ Qᵀ.

The pinned bare variance at L=3 implies Re A≥g I, g=1/1296, uniformly on our chart. Norms ‖D_W‖≤13, ‖A‖≤14 and ‖D₁(U)+R'ᵀR'‖≤B₂=4+3/g follow from the Wilson stencil and contractions of the averages. No inverse of the physical D_W is used. Here and below Re M means (M+M†)/2.

Consider a fine flat gauge field with all nontrivial links on the temporal seam, where the fundamental link is iσ₃. In the adjoint two-plane perpendicular to σ₃ the seam gauge sign cancels the antiperiodic spin sign. A fixed nonzero constant spinor v in this color plane is a genuine thermal covariantly constant vector. QᵀQ v=v and u=Qv is uniform on the intermediate lattice in the same spin convention. Then D₁(U)u=3m u/(1+m). On the independently retained intermediate gauge field V, use the same temporal holonomy and identity links except in one spatial direction, where all links have adjoint angle θ=2π/3 around σ₃. Both gauge fields are flat. The commuting path rotations make R'u=0: the sum in that direction is I+A_θ+A_θ⁻¹=0 on this plane. Consequently:

- At m=0, the **actual unaveraged joint two-stage fast operator** has a kernel, because its first pivot A is invertible and the second Schur complement kills u.
- At any strictly negative m in the chart, the same vector has negative Hermitian Rayleigh quotient for the second pivot. At θ=0 the fields are linked and the pivot is strictly accretive. Varying θ therefore necessarily crosses the *accretivity* boundary. This does not imply a nonnormal operator zero at m<0.
- The actual tagged gauge kernel has strictly positive density at every U,V: positive noise in each admissible tag, nonnegative likelihood, likelihood sum one. The configuration pair is in its support. For m<0 the negative Rayleigh quotient persists on an open neighborhood. This rules out an all-pairs accretive pivot premise, not positivity of the gauge-averaged generated operator or the full body.

## 2. Exact generated second quadratic and a local mismatch price

With V fixed, define the first-step positive probability law on fine U and tags t by

    ν_V(dU,dt) = const · p₀(U) ℓ(U,t) exp[−β E₁(U,t;V)] dU,
    p₀(U)=Pf(C A)/Pf(C),
    E₁=S_W(U)+k₁∑_e price(V_e prediction_t(U)_e⁻¹).

The noise normalization and physical fermion kernel normalization are independent of U,t and cancel. For n_j=6|Λ_j|, we have g^(n₀)≤p₀≤14^(n₀) by invertibility and singular values, with positive oriented sign: the straight line from A to identity is accretive and obeys the Wilson charge reality. Integrating U at the first step gives the exact normalized retained polynomial

    E₁,ferm(V,χ)=∫ exp[−χᵀ C D₁(U)χ/2] dν_V.

Its logarithmic degree-two coefficient is D_gen(V)=∫D₁(U)dν_V; the higher degrees are retained, not discarded. Thus the second fast matrix of the actually generated quadratic is M₂,gen=D_gen+R'ᵀR'.

**Linked half-penalty computation.** In the joint block matrix for fast fine and intermediate variables replace the second penalty by h=1/2,

    J_h = [[A,−√3 Qᵀ], [−√3 Q, 3I+hRᵀR]].

Eliminating the lower variable in the form leaves a fine Hermitian penalty h Qᵀ Rᵀ (3I+hRRᵀ)⁻¹ RQ, at least (1/7)(RQ)ᵀ(RQ). The linked L=9 variance [equation (16)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md) gives ‖u‖²≤‖RQu‖²+209952∑_μ‖(T_μ−1)u‖². Since 1/7≥1/419904, the completed fine form is at least d‖u‖², d=m+1/419904. More precisely for intermediate vector v,

    Re⟨(u,v),J_h(u,v)⟩ ≥ d‖u‖²+3‖v−Ku‖²,
    K=√3(3I+hRᵀR)⁻¹Q,     ‖K‖≤1/√3.

Weighted Cauchy–Schwarz in ‖v‖≤‖u‖/√3+‖v−Ku‖ shows that this form is at least γ(m)‖v‖², γ(m)=3d/(1+d). Set u=√3 A⁻¹ Qᵀv to identify the Schur pivot; no normality of A is assumed. Hence Re(D₁(U)+RᵀR/2)≥γ(m)I≥γ_* I, with γ_*=3/839809.

**Actual penalty.** The elementary inequality ‖R'v‖²≥‖Rv‖²/2−‖(R'−R)v‖² yields a pointwise lower bound even on bad pairs. Define

    D_loc(V)=max_{positive coarse e} E_{ν_V}‖Ad(V_e)−Ad(T(U)_e)‖².

Every endpoint of a ratio-three cell has a convex distribution of paths of length ≤4 inside that cell. Telescoping both transported path products and Cauchy–Schwarz give an expected square of the endpoint transport difference at most 16 D_loc(V). The same norm holds for reversed edges, and matching fermion seam signs have norm one. A row has 81 endpoints, prefactor 1/9 and weights summing to one per endpoint: its squared output is bounded by (1/81) times the sum of the endpoint matrix-difference squares, times the squared input norm in that cell. Sum over disjoint cells, keeping v deterministic. Thus

    E_{ν_V}‖(R'−R)v‖²≤16 D_loc(V)‖v‖²,
    Re M₂,gen(V)≥(γ_*−16 D_loc(V)) I.                 (A)

The maximum is **outside** the expectation. Rare discrepancies at separated bonds need not be simultaneously excluded. This sandwich directly proves the needed second Gaussian pivot on the true, gauge-averaged Stage-1 history from local second moments.

## 3. The actual tagged law supplies a finite-geometry collar

Use SU(2) quaternion chord distance |U−V|, so |U−V|²=2 price(UV⁻¹); ‖Ad U−Ad V‖≤2|U−V|. Denote the fixed patch radius by R_p=3(J+3), its number of patch points by M=(2R_p+1)^4, and its number of path orders by o. The following convenient constants are deliberately nonoptimal:

    ℓ=64(R_p+3),   C_path=2ℓ⁴,   C_pr=4(2Mo+1)² C_path,
    C_*=max(8 C_pr,16/k_-).

They depend on the fixed StepData patch and noise bounds, not on N. If the stages use different choices, take the larger constants and patch sizes. For each positive coarse bond e, fix a lifted neighborhood B(e) containing the two patches and all reordered paths used below (a sup-distance 2ℓ box about its initial fine center suffices). Count a fundamental plaquette at most once in S_{B(e)}; a walk can revisit it and the bound below accounts for that by counting swaps. Let T(U)_e be the straight three-link transporter, including the matching AP spin sign only after taking the adjoint.

We claim for every fine U and every simultaneous tag t that

    |prediction_t(U)_e − T(U)_e|² ≤ C_pr S_{B(e)}(U),                 (B)
    ‖Ad V_e−Ad T(U)_e‖²
      ≤ C_*[S_{B(e)}(U)+k₁ price(V_e prediction_t(U)_e⁻¹)].        (C)

**Path and predictor calculation.** Every path comparison used here is a comparison of lifted words with identical endpoints. For total word length ≤ℓ, swapping adjacent steps in distinct coordinate directions and cancelling inverse pairs compares it to the grouped coordinate word in at most ℓ² swaps. Each nontrivial swap gives one plaquette holonomy, conjugated by unitary products. Telescoping costs at most ℓ² times the largest chord defect in the encompassing B(e), hence squared at most C_path S_{B(e)}. This works on the torus by doing the swaps on the lift and charging each traversal even when it is a repeated plaquette.

For the minimizing frame branch, the centered axial frame is a competitor and its score is ≤C_path S_{B(e)}/2. For each site z the summand comparing the origin to z along that same axial order has squared chord |h(z)−h_axial(z)|² and weight 1/(M² o) in the score (the price includes 1/2). Thus the actual selected frame differs from the axial frame by squared chord at most M² o C_path S_{B(e)}. For a fallback frame the two normalized paths differ by a single lifted loop and satisfy the same bound. In either case replacing the two frames in the straight connector at z by centered axial frames costs at most 2 M√o times √(C_path S_{B(e)}); the axial connector differs from the central straight transporter by one more lifted loop. All lengths fit ℓ: paths from a patch origin have length at most 4R_p; a normalized fallback word is at most 12R_p, and both sides of any connector comparison add a three-link straight bridge. For the minimizing predictor v, weighted comparison with the central transporter H=T(U)_e gives
`|v−H|² ≤ 2 Σ_z w_z |v−Y_z|² + 2 Σ_z w_z|Y_z−H|² ≤ 4 max_z |Y_z−H|²`.
A fallback predictor equals one Y_z. This proves (B). The two-factor chord triangle and adjoint bound prove (C). Definitions used here: [gauge frames and predictors](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Patch.lean#L94-L164).

This calculation also proves the *scalable local intake test* for the generated second quadratic:

    sup_{V in chart, e} E_{ν_V}[
        S_{B(e)}(U)+k₁ price(V_e prediction_t(U)_e⁻¹)
    ] ≤ γ_*/(32 C_*)   ⇒   Re M₂,gen(V) ≥ γ_*/2.                (D)

This is a posterior expectation at fixed **actual** V, not the forward unconditioned bond-noise average. The latter alone does not prove (D). And (D) does not give positivity of an expectation of Pfaffians of these matrices.

**Finite actual estimate.** Fix any flat intermediate V⁰ and take V within quaternion sup distance η of V⁰. There is a flat fine lift U⁰ satisfying T(U⁰)=V⁰. For example, gauge the commuting holonomies of V⁰ to periodic seams, put the same commuting holonomies on the fine seams, and extend the coarse gauge transformation to the fine centers. At S_W(U⁰)=0 (B) implies prediction_t(U⁰)=V⁰ for all tags, exactly in fundamental SU(2). If all fine links lie within chord radius r≤1 of U⁰, then each plaquette defect is ≤8r², and each lifted path comparison in the proof of (B) is bounded instead by squared chord 16ℓ⁴r² (every swap has chord ≤4r). Hence

    |prediction_t(U)_e−T(U)_e|² ≤ 8 C_pr r²,
    |T(U)_e−V⁰_e| ≤ 3r.

Let P₀=6N⁴, E₀=4N⁴, E₁=4(N/3)⁴ count fine plaquettes, fine links and intermediate links. On this product ball the total energy in ν_V obeys E₁(U,t;V)≤K_η η²+K_r r², with volume constants

    K_η=(3/2) k_+ E₁,
    K_r=8P₀+(k_+/2) E₁(27+24 C_pr).

Here E₁ without arguments denotes the link count, whereas E₁(U,t;V) is the tagged energy. This ball estimate holds for all tags including the fallback, so it requires no estimate on one tag's individual likelihood. Haar measure of a chord ball of radius r is ≥r³/24: the polar subball of angle r suffices and sin θ≥θ/2 for 0≤θ≤1. Choose r=β^(-1/2), use p₀≥g^(n₀) on the ball, p₀≤14^(n₀) everywhere, and sum tag likelihoods. The genuine posterior then satisfies, for any x≥0,

    ν_V(E₁(U,t;V)>x) ≤ min(1, exp[H_β−β(x−K_η η²)]),
    H_β=n₀ log(14/g)+E₀ log 24+(3/2) E₀ log β+K_r,
    E_{ν_V} E₁(U,t;V) ≤ K_η η²+(H_β+1)/β.                   (E)

The last inequality follows by integrating the tail, splitting where its exponential becomes one. The use of a product Haar ball is an actual finite-geometry estimate, uniform in the flat center, the mass strip and k_1. It has H_β=O(N⁴(1+log β)), not O(log β) uniformly in cutoff.

## 4. Full second fermion body and full second output

Put ε_*=γ_*/(32 C_*). On the event E₁(U,t;V)≤ε_* every link mismatch is ≤C_* ε_* in squared norm. The cellwise deterministic version of the same inequality used in (A) gives Re M₂(U,V)≥γ_*/2, where M₂(U,V)=D₁(U)+R'ᵀR'. Its oriented Pfaffian p₂(U,V) is then at least a=(γ_*/2)^(n₁); globally |p₂(U,V)|≤b=B₂^(n₁). Both Pfaffians p₀,p₂ use division by the charge Pfaffian in their own variable space; Wilson charge reality gives a real p₂ even on bad pairs. The exact second Berezin integral at zero second output, before the gauge average over V, is a positive prescribed kernel constant times the first body and E_{ν_V} p₂, by Fubini. This identity includes every higher term of the generated incoming Grassmann polynomial, not just its quadratic. In particular requiring the explicit bounds

    K_η η² ≤ ε_*/4,
    (H_β+1)/β ≤ ε_*/4,
    exp[H_β−(3/4)β ε_*] ≤ a/[2(a+b)]                         (F)

yields simultaneously Re M₂,gen≥3γ_*/4 and E_{ν_V}p₂≥a/2. This proves positivity of the full second fermion body at V in this finite small-field chart. It does not imply that the normalized full-body factor is within distance one of unity, or that the full-body relative estimate for the irrelevant polymer series holds.

There is also a statement for the **actual second gauge-pushed output body**, without dropping any bad intermediate configurations. At fixed output W all fine and intermediate gauge integrations run over the full original compact group. Use both sets of joint tags, with law proportional to

    p₀(U) ℓ₁(U,t₁) ℓ₂(V,t₂) exp[−β E₀₂],
    E₀₂=S_W(U)+k₁ Σ_{e₁} price(V_{e₁} prediction¹_{t₁}(U)_{e₁}⁻¹)
                +k₂ Σ_{e₂} price(W_{e₂} prediction²_{t₂}(V)_{e₂}⁻¹).

After normalization this is a positive probability. The full second output body is its p₂ expectation times positive kernel/normalization factors. If W is within η of a flat W⁰, lift W⁰ first to flat V⁰ then to flat U⁰. On the product r-balls of U and V about those lifts we now have

    E₀₂ ≤ K_η,out η² + K_r,out r²,
    K_η,out=(3/2) k_+ E₂,
    K_r,out=8P₀+(k_+/2)[E₁(3+27+24 C_pr)+E₂(27+24 C_pr)],

where E₂=4(N/9)⁴. The E₁(3+27+24 C_pr) term uses |V−V⁰|≤r rather than a fixed η at the first stage. The Haar product now costs E₀+E₁ links; each tag likelihood sum is still one. Replace K_η,K_r in (E) and (F) by these constants and E₀ in the Haar factors of H_β by E₀+E₁. Since E₀₂≤ε_* implies the same good first-stage mismatch condition, the complete second gauge-pushed output body is strictly positive at such W. This is a full integrated result, not a restriction of its intermediate law. There is no claim that the conditional body at every possible V is positive or that all coarse output W are in this collar.

Both sets of inequalities (F) hold uniformly on the explicit types η≤cN^(-2), β≥C N⁴ log N with c sufficiently small and C sufficiently large depending only on k_± and the fixed patch. This follows because K_η=O(N⁴), H_β=O(N⁴[1+log β]) and log((a+b)/a)=O(N⁴); for β≥C N⁴ log N the ratio (1+log β)/β decreases. In the whole strip m can be tuned continuously across zero without hitting either of these particular first- or second-step structural boundaries on the stated collars. Any m=O(β⁻¹) eventually belongs to the strip, but the actual chart's required β scale is much larger than the physical β≈const·log N trajectory. The finite result also leaves the topological role of this collar at the eventual tuned Ward root unpaid.

## 5. A volume-uniform quadratic estimate at symmetric actual centers

The global tail in (E) is not needed for the generated Gaussian pivot if the fixed intermediate configuration has a spatially extensive symmetry orbit. Let M_1=N/3 be its side. Fix an integer p≥1 dividing M_1. Suppose V is invariant **up to coarse gauge transformation** under the subgroup of shifts by p coarse lattice units in each direction, and its quaternion sup distance to a flat V⁰ is at most η. In particular every exactly flat V satisfies this assumption with p=1 and η=0: its four holonomies commute, and it is gauge equivalent to a constant commuting set of root links. This assertion concerns the intermediate gauge field, not a restriction of the integrated fine gauge law.

The actual conditional measure in §2 is gauge and translation covariant. To check the statements needed here: the weights S_W and p₀ are invariant under simultaneous gauge transformations and translations of their original fine fields. For p₀, the charge congruence has determinant one, including the AP site signs; each site has twelve gluino coordinates and the original transfer spins are not changed. Q_1 intertwines the translated AP fields because its centered cell moves by entire blocks, with the lifted spin signs. The normalized Haar product is invariant. Each tagged frame mass, the score of the uniquely minimizing branch, fallback transported words, likelihood and noise price in the actual kernel are translated with their sites and bonds. Gauge covariance follows since the patch frame is pinned at its own center: translated/gauged rooted paths change by endpoint gauge transformations, and the minimizing frame and minimizing predictor inherit the same covariance by uniqueness. A coarse gauge transformation extends to the fine sites by specifying it on the retained roots and choosing arbitrary values elsewhere. Hence after translating V and compensating by its coarse gauge transformation, the fixed-V posterior leaves the distribution of each translated fine plaquette defect and tagged noise price unchanged.

Every fine plaquette and tagged intermediate noise bond has orbit cardinality (M_1/p)^4 under this subgroup. Defects are nonnegative, so the expectation of any one mark is at most E_{ν_V} E₁/(M_1/p)^4. This avoids a union bound or a demand that all noise bonds in a history be small. Let P_B=max_e #{fundamental plaquettes in B(e)}; this is a fixed patch constant, for example ≤6(4ℓ+3)^4. From (C) and (E),

    D_loc(V) ≤ C_*(P_B+1) (p/M_1)^4 E_{ν_V} E₁
             ≤ C_*(P_B+1) p⁴ [6 k_+ η² + (h(β)+81/N⁴)/β],
    h(β)=81[6 log(14/g)+4 log 24+6 log β+48]
         +2 k_+(27+24 C_pr).                                      (G)

All constants are explicit and no replicated Pfaffian or gauge-averaging replacement is used. For bounded p, take η sufficiently small (independent of N), then β sufficiently large (independent of N), so (G) is ≤γ_*/32. This proves Re M₂,gen≥γ_*/2 on the actual two-scale quadratic chart at those centers. It applies even for physical β increasing logarithmically in N and all masses in the common strip, hence for an O(β⁻¹) negative-to-positive mass interval. This pays only a generated-quadratic part of common admission at symmetry centers. It says nothing yet about arbitrary coarse fluctuations, signed full-body positivity at those couplings, common coordinate mass faces, or stationarity. At non-symmetric V the finite collar in §3 remains valid, but dividing by the volume without a conditional local estimate or symmetry is unjustified.

## 6. Use in physical shooting and verification boundary

For bare-trial coupling and mass dials staying in the quoted chart, the exact one- and two-step complete unnormalized marked distributions are continuous in the real dials at each fixed geometry; normalized marked ratios are continuous where their exact divisors are nonzero. Indeed the two successive gauge normalizers are positive at real noise parameters and the finite Berezin polynomials retain all marks, including contacts. The tags/branches depend on compact gauge fields, not on the dial; dominated convergence over Haar gives continuity. Any smooth further fitted noise parameters must stay in the same k_i interval. Older divided-by-Pfaffian pointwise Ward integrands are not used. The original Ward determinants can be read after both exact source transports and terminal integrations: normalization of the gauge and fermion kernels gives equality of original marked integrals, not a new formal mass definition. The distinction between the actual raw Ward numerator P, the fitting determinant δ, and the terminal scheme coordinate U in the November donor remains essential.

What can be imported into a November-style chart: the linked collar does not cross the first bare gap boundary; the true second generated quadratic has a replacement on the explicit finite collar or on bounded-period centers by (G); the full second pre-/post-gauge body is positive on the stronger finite collar. To finish shooting with β of physical size still requires (D) for genuinely nonsymmetric surviving histories or a valid localization to the permitted collar, a **signed full-body**/higher-cumulant estimate at that scale, the coupled endpoint gauge signs, and the signed physical Ward numerator brackets together with the fitting determinant and original signed partition at the selected root. A conditional estimate for the full body cannot follow from the sign of an averaged matrix; for example equal two-pair diagonal data (-1,10) and (10,-1) average to a strictly positive matrix but both Pfaffian products are negative. This is an abstract algebraic warning, not a counterexample at a physical coarse field.

Unconditional new results here: an exact full-support flat two-stage obstruction to a pointwise linked-field import; local-moment transfer to the actual generated quadratic; quantitative finite-chart full second body positivity; and a logarithmic-coupling, volume-uniform generated second gap on symmetric centers. No physical Ward root, all-depth trajectory, milestone or score is claimed. The finite rational companion checks the exact completed form, AP/rotation identities, path normalization and local expectation placement, determinant tail inequalities, and volume factors. It is not a Haar simulation. New Lean declarations were not compiled in this run; the donor theorem citations identify donor logic only.

A separate ChatGPT RG reviewer also checked the added translation argument against the original tagged Patch/Block definitions, AP orientation, all four shift orbits, and the exact (p^4) and (81/N^4) volume factors. The checked physical-coupling claim is the generated **quadratic** gap at the specified symmetric centers, not an integrated signed-body margin.

## Independent internal review and verification

The separate ChatGPT RG lane checked the pinned Patch/Block predictor geometry, one-link local mismatch transfer (maximum of expectations, not the reverse), the two real oriented Pfaffian factors and full Berezin Fubini, and the finite-volume Gibbs budget on the original tagged law. The root reran `python3 -I -B verify_two_scale_common_collar.py`: 1,600 linked quadratic checks, seven AP/rotation controls, 1,080 path-weighted checks, and 53 signed-body/volume controls. These are finite algebra and geometry checks. Neither `beta` of order `log N` for the full body nor physical Ward shooting is concluded. No milestone credit.


## Nonsymmetric admission and the remaining local exterior estimate

B08 and C15 interface. Use the actual bare ratio-three Wilson–Majorana first step and the original smooth tagged October gauge law, with its deployed Branches/BlockControl. The notation is that of the common collar estimates above. No Lean result, signed full-body bound, Ward root or scoring claim.

### 1. An actual nonsymmetric collar at logarithmic running

Fix any flat reference V0 (or bounded-period reference already proved to have vanishing local mismatch at the stated rate) at the same finite geometry, beta, mass and first penalty k1. A common coarse gauge change can be used before measuring distance; all mismatch norms and scalar expectations transform equivariantly. Let delta_e=|V_e−V0_e| in quaternion chord, delta_max=max delta_e and B=beta*k1*sum_e delta_e. Write nu_V for the full positive conditional first-body law in U and its original tags. Its Wilson action, its positively oriented first Pfaffian p0, its likelihood weights, its prediction, and the link-independent noise normalization are unchanged by varying only the fixed output V. A fixed unit quaternion q satisfies

    |price(V_e q^-1)−price(V0_e q^-1)|=|<V_e−V0_e,q>|<=delta_e.

Thus the unnormalized density ratio lies in [exp(-B), exp(B)] on its same support; after dividing by the actual conditional normalization,

    exp(-2B) <= d nu_V/d nu_V0 <= exp(2B).

The actual A/C local mismatch obeys

    D_loc(V) <= 2 exp(2B) D_loc(V0)+8 delta_max^2,

since ||Ad V−Ad V0||<=2 delta_e and ||A+B||^2<=2||A||^2+2||B||^2. At flat V0 the #292 symmetric source gives D_loc(V0)<=C (1+log beta)/beta uniformly in N and in the admitted bare mass strip. Hence for any fixed 0<theta<1,

    sum_e delta_e <= theta log(beta)/(2 beta k1)

implies D_loc(V) <= 2 C (1+log beta) beta^(theta−1)+8 delta_max^2. In particular the L=3 second generated Gaussian pivot is >= gamma_*/2 for sufficiently large beta uniformly in N, by (A)/(D); this applies at beta proportional to log N. Perturbations may be at arbitrary locations, nonperiodic, and supported on any subset subject to the displayed total budget. For finitely many perturbed bonds their sizes can be of order log log N / log N, independently of spatial location. This proof does not divide a global energy by volume at the nonsymmetric V. It does not cover a volume-independent sup-radius neighborhood of every nonperiodic coarse orbit or estimate the signed second body.

### 2. The exact local conditional pressure on the actual tagged law

Let A be a set of editable positive fine links containing every edge of the target plaquette neighborhood B(e). It can be chosen with cardinality and diameter bounded in terms of the fixed original patch. Pin all fine links outside A. Activate every site tag x whose frame-patch reads intersect A. Activate every bond tag with an active endpoint site tag or whose straight three-hop connector bridge (for any connector offset) reads an edge of A; include target bond e even if redundant. Call these sets S_A,T_A. Pin all inactive tags. Directly from the original Patch/Block definitions, every inactive frame/predictor likelihood and inactive noise factor is then independent of U_A and of the active tags: any bond that could depend on an active endpoint was included. Any outside data of zero original conditional likelihood are irrelevant to the disintegration.

For almost every outside data xi, the exact conditional law is proportional to

    p0(U) exp(-beta E_A(U,t;V)) L_A(U,t) prod_{a in A} Haar(dU_a),

where E_A sums every Wilson plaquette meeting A and every active bond noise term, and L_A is the product of active site frame masses and active bond predictor masses. For each fixed U and inactive tags the active weights sum to one: first sum the active bond tags at fixed site tags, then the active site tags. This explicitly handles zero-likelihood branches without pinning or inserting a fictitious active tag. The target nonnegative mark M_e=S_B(e)+k1 price(V_e prediction_t(U)_e^-1) is part of E_A.

The dependency region of E_A and L_A includes just the one-plaquette Wilson boundary and the finite-radius patches and bridges of affected bonds. All frozen reads in that finite region form a local collar of A; there are no long-distance tag dependencies. The only remaining global factor is the same original p0(U). The actual finite-link Pfaffian rank oscillation on the bare accretive strip bounds its max/min across A at fixed exterior by

    R_A = (1+9/g)^(16 |A|),       g=1/1296.

This is the general-gap form of the pinned W5 conditional determinant bound, not the numerical 973^(16|A|) that requires the stronger stated g=1/108.

Suppose an exterior xi supplies b(xi) and nonnegative epsilon(xi) with E_A>=b(xi)+M_e on all supported histories, and an r-product Haar ball on A on which every active tag has E_A<=b(xi)+epsilon(xi)+C_A r^2. It suffices more generally that at every point of the ball the favorable active tags have total likelihood at least a fixed c0>0; add log(1/c0) below. For r=beta^-1/2, Haar mass at least (r^3/24)^|A|, both parts of the normalized law give

    Pr(M_e>x | xi) <= min[1, exp(H_A - beta (x−epsilon(xi)))],
    H_A= log R_A + |A| log24 +(3/2)|A| log(beta)+C_A,
    E(M_e | xi) <= epsilon(xi)+(H_A+1)/beta.

The scalar p0 factor pays only one oscillation R_A: use its max in the numerator and min in the common denominator. All quantities here are local except this already-quoted finite-rank comparison. The exact fresh input to generalize the nonsymmetric physical collar is a uniformly small E_actual epsilon(xi) or an equivalent actual conditional bound. Integrating the inequality then gives the target (D) on the full original conditional law. It is not enough to call outside noise or boundary energy rare under a different measure.

A proved restricted case is when the frozen reads in the local collar are epsilon_ext-close in chord to one flat comparison U_star and the retained V on affected bonds is zeta_ext-close to T(U_star). Take the product r-ball around U_star on A. Every needed local link is within u=max(r,epsilon_ext) of its flat value. Wilson price is then at most 8 u^2 per plaquette; the pinned predictor path estimate gives |prediction−T(U)|^2<=8 C_pr u^2, while |T(U)−T(U_star)|<=3u. Therefore every tag on the comparison ball satisfies

    E_A <= 8 #P_A u^2
            +(k_+/2) #T_A [3 zeta_ext^2+(27+24 C_pr) u^2].

Take b=0 and epsilon(xi)<=C_A(epsilon_ext^2+zeta_ext^2). This is a genuine nonsymmetric conditional bound even when distant coarse/fine fields are not flat; unconditional use still requires control of the actual exterior collar cost.

Locality does not make the boundary cost vanish uniformly. Freeze the perimeter of a lifted 1-by-2 plaquette rectangle to holonomy -I and leave their common middle link editable. The two boundary-conjugated plaquette products multiply to -I, so their real traces have opposite signs and the two Wilson prices sum exactly to 2 for every edit. More generally a fixed boundary loop -I filled by k plaquettes costs at least 2/k by chord and Cauchy. This is a local obstruction to a universal zero-baseline clean insertion, not a counterexample to (D) under the actual law; one could subtract the unavoidable boundary floor, or prove those exterior data rare.

### Source pins and verification

- Original October Patch and Block definitions at yang-mills-group/YM b379615f559643d30b49fb2e05e1efb83d755fc8: submissions/openai-20261028/submission/YM/RG/Patch.lean (frames, predictor and masses, especially lines 99–179), and YM/RG/Block.lean (connector, likelihood, noise, and chosen, lines 32–71 and 114–136).
- First-body Pfaffian finite-link comparison at lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory 2bc49aaff6fcbe8e9540c05a3938772989327073: n1/research/october_route_20261125/w5_soul_step/conditional_measure/determinant_gauge/local_pfaffian_reweight_and_invoice.md, Eqs. (1)–(9).
- Ward Mass two-scale common collar equations (A)–(G), reviewed independently; exact Python replay of that underlying proof passed 2,740 checks. Supplemental JavaScript replay checks normalized likelihood, active-tag sum, and two-plaquette boundary arithmetic; it is not a Haar simulation. No Lean run.

```js
// Exact algebra controls for the nonsymmetric likelihood and local pressure checkpoint.
(() => {
  let checks=0;
  const check=(yes,why)=>{if(!yes) throw Error(why); ++checks;};
  const sum=a=>a.reduce((p,q)=>p+q,0n);
  for(let a=1n;a<=6n;a++) for(let b=1n;b<=6n;b++)
    for(let r=1n;r<=6n;r++) for(let s=1n;s<=6n;s++) {
      const weights=[a,b,1n], tilt=[r,s,2n], total=sum(weights);
      const lo=tilt.reduce((m,x)=>x<m?x:m,tilt[0]);
      const hi=tilt.reduce((m,x)=>x>m?x:m,tilt[0]);
      const newTotal=sum(tilt.map((x,i)=>x*weights[i]));
      for(const x of tilt) {
        check(x*total*hi>=lo*newTotal,"lower normalized RN ratio");
        check(x*total*lo<=hi*newTotal,"upper normalized RN ratio");
      }
      const marked=weights[0]*tilt[0]+4n*weights[2]*tilt[2];
      check(marked*total*lo <= hi*newTotal*(weights[0]+4n*weights[2]),
            "RN moment price for a nonnegative mark");
    }
  // Two active site tags, two active bond tags. Each bond's branch may use
  // both site tags, including zero entries, but conditional tag sums are one.
  for(let p=0n;p<=10n;p++) for(let q=0n;q<=10n;q++) {
    let total=0n;
    for(let i=0;i<2;i++) for(let j=0;j<2;j++){
      const f=[p,10n-p][i], g=[q,10n-q][j];
      const u=BigInt(3*i+7*j), v=BigInt(2*i+4*j);
      for(let k=0;k<2;k++) for(let l=0;l<2;l++)
        total+=f*g*[u,10n-u][k]*[v,10n-v][l];
    }
    check(total===10n**4n,"active likelihood including zero tags");
  }
  for(let a=-9n;a<=9n;a++) for(let b=-9n;b<=9n;b++)
    check((a+b)**2n<=2n*a*a+2n*b*b,"mismatch squared triangle");
  for(let j=0n;j<=40n;j++){
    const q0=121n-j*j, q1=22n*j, d=121n+j*j; // q=(q0+i q1)/d
    const r0=-q0, r1=q1; // r=-q^-1
    check(q0*q0+q1*q1===d*d,"unit quaternion");
    check(q0*r0-q1*r1===-d*d && q0*r1+q1*r0===0n,"fixed minus-one boundary product");
    check((d-q0)+(d-r0)===2n*d,"two Wilson plaquette prices sum to 2");
  }
  check(1n+9n*1296n===11665n,"correct finite-link constant at stated g");
  return {checks, scope:"exact algebra only, not a Haar simulation",noLean:true};
})()

```
