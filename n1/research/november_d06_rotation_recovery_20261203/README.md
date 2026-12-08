# D06 rotation defects in the original Wilson–Majorana source functional

The continuation establishes a sharp $O(a^2)$ arbitrary-rotation bound for separated, propagating gluino and curvature sources at a signed Ward mass calibrated at fixed physical distance. It also treats nonradial mass tests at logarithmic gauge coupling on a different, restricted signed mass window. [Theorems, calendars, verification and remaining interacting estimate](separated_rotation.md)

An exactly computable three-gluino equation-of-motion source distinguishes a diagonal rotation defect from a thermal one. After all power-divergent contacts are removed, a compact, spin-polarized test still has an order-one rotation defect. An explicit finite contact subtraction restores arbitrary physical rotations for this ordered pair with a sharp $O(a)$ error. A second example has separated ordinary gluino sources and a nonzero defect after gauge integration. [Local contact theorem](cubic_contact.md), [thermal theorem](thermal_obstruction.md)

| Assignment | Record |
|---|---|
| Task | [Issue #300](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/300), `november-d06-rotation-recovery-20261203`, 3 December 2026 |
| Operator and author | Renko6626, research by OpenAI Codex (GPT-6) and its parallel research lanes |
| Input and branch | `496b64b7c802cf87e13431a8b22630ea45a352a2`, `work/300-november-d06-rotation-recovery` |
| Route | Original Wilson gauge action, one adjoint Wilson–Majorana gluino, spatial P, temporal AP, original signed source-free normalization |
| Frozen acceptance | [D06, one point](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/milestones/catalog.md#d06). Current Wilson standing is partial, 0/1. |
| First missing estimate | Control on the tuned history of the signed angular response of arbitrary compact renormalized sources, including rotated spin labels, relative-coordinate dependence and collisions. |
| Independent review | Separate OpenAI Codex reviewer under Renko6626. Approved the bounded research result and bound the decision to 13 file hashes. [Review and reproduction commands](review.md) |

## Results and domains

1. **Local three-gluino contact.** For $X=\epsilon_{abc}(D_W\chi)^a(D_W\chi)^b(D_W\chi)^c/6$ with symmetric spin indices, the normalized $X,\bar X$ kernel is the third symmetric power of the on-site or one-bond Wilson spin block. All other displacements vanish. The undivided identity holds on every gauge background including singular ones. The engineering dimension of $X$ is $15/2$. After power subtraction, rotating an eleventh-degree compact test from a coordinate axis toward $(1,1,1,1)/2$ gives a limiting defect of $-16371/16384$. Projecting the eleventh contact jet onto its Spin(4)-invariant part yields bound (7). A twelfth-degree test has defect $(31/80)a$ times the sampled anchor integral. The specified normalization is for this ordered contact pair. [Proof and source-mixing coefficients](cubic_contact.md)
2. **Two equation-of-motion endpoints.** Reverse adjoint transport closes a gauge-invariant contact with exactly the Wilson spin stencil. For isotropic hopping and bounded dimensionless bare mass its arbitrary-rotation defect is $O(a^2)$ in every common chart containing the supports and their bonds. A fixed cubic relative test attains that order. Velocity and Wilson anisotropies enter separately. [Bound (3)](eom_stencil.md)
3. **Separated scalar mass pairs.** At $m>-1$ the original thermal trace bounds the signed two-insertion coefficient by $B_1B_2$, where $B_i=|z_i|a^{-3}6/(1+m)+|b_i|$ for a physical mass mark $z_i a^{-3}M_x+b_i\mathbf1$. For tests $F$ whose center integral $\int F(x,x+r)\,dx$ is radial or zero, the arbitrary-rotation defect decays faster than any power of $a$ when the costs grow at most polynomially. Separated, nonradial anchor tests are included. General tests leave a signed pairing with the angular variation in $r$. Continuous simultaneous translations produce only the center quadrature error for every compact test of this scalar pair. [Transfer bound and Poisson estimate](center_average.md)
4. **Separated thermal obstruction.** On the isotropic $2^4$ torus a spin-rotated pair of ordinary local cubic gluino sources has zero temporal correlation. Its spatial numerator is a nonzero polynomial of degree 90 in $d=m+4$ at each fixed $\beta\ge0$. At $d\ge224e^{6\beta}$ the defect is at least $e^{-12\beta}/(16d^6)$ with the stated unit-field normalization. Both tests use the same gauge-integrated Majorana law. The explicit interval is heavy and the exceptional masses may include a tuned mass. This example establishes failure of exact finite-regulator seam-swapping symmetry. [Proof and constants](thermal_obstruction.md)
5. **General finite regulator.** Every specified polynomial source word has an arbitrarily accurate two-sided rotation-defect enclosure on an individual finite lattice for nonzero original $Z$ and certified inputs. The known remainder contains the signed denominator margin. No cutoff-uniform small value follows from the algorithm. A high-order discretization of the donor angular derivative separates kinematic test error from the signed dynamical residual. [Finite Haar certificate (3)](finite_certificate.md), [angular Ward estimate (8)](angular_ward.md)

The pinned massive-QCD construction integrates a position-and-label Ward identity on separated configurations. The chiral construction also proves an obstruction to transporting all tightly localized words at fixed resolution. The source audit records precisely where the original Wilson–Majorana estimates would enter. [Declarations, proofs, hypotheses and source pins](november_transfer.md)

PR #268 was read at `4421af32e6feb07f36907f27edde598c626f10e9` and rechecked at `a087f7ffdfee59c18368c24a160109bbba025455`. The intervening updates include a positive-sea mass susceptibility estimate and conditional spin-resolved Ward determinant inputs. Neither evaluates the general angular residual. PR #283 at `44c89a1f7d6e4ab8d8e8e6228d50ba05534dd0c5` treats representation branching and elementary Berezin contacts. PR #276 at `085b5fa1c056d0ea136a8e2f5cc213beaa6a8c04` uses conditional continuum reconstruction. [Inspected #268 susceptibility proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a087f7ffdfee59c18368c24a160109bbba025455/n1/research/openai_november_reproduction_20261201/majorana_elimination/endpoint_pressure_curvature_coefficient.md), [#283](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/283), [#276](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/276)

## Validation

Both local Lean modules and their two repository dependencies were rebuilt with Lean 4.19.0 at trust level zero. The author and independent reviewer ran all four Python checks. Python was 3.12.14 with SymPy 1.14.0 and NumPy 2.3.5. [Exact commands, outputs, axiom reports and file hashes](review.md)

| Executable | Observed result |
|---|---|
| [verify_rotation.py](verify_rotation.py) | Passed undivided signs, singular-fiber control, spin/color Wick contractions, rational rotation and homogeneous contact discrepancies, including $-14112/390625$ in the first jet. |
| [verify_thermal.py](verify_thermal.py) | Passed symbolic quaternion determinants, Spin lifts, six-source Pfaffian expansion, the nine remaining internal-pair terms, lower-bound constants and the flat $19/325$ control. |
| [verify_physical_stencil.py](verify_physical_stencil.py) | Built a full non-flat $3^4$ AP/P Wilson matrix over $\mathbb F_{65537}$. All 972 pivots, 96 inverse columns, 11,664 double-EOM entries and their nine-site support passed. Also checked center quadrature, angular stencil orders 2 through 24, and the sharp contact constants. |
| [finite_certificate.py](finite_certificate.py) | Checked the mean and square of a 64-monomial SU(2) plaquette. A rational signed scalar control enclosed 16 at order 18 to width below $10^{-6}$. No complete physical-lattice quadrature on a tuned trajectory was executed. |
| [MajoranaContact.lean](MajoranaContact.lean), [CubicStencil.lean](CubicStencil.lean) | Eight public declarations on undivided integer Pfaffians, the color Wick determinant, a Clifford plane, the cubic discrepancy and a rational rotation. Printed axiom dependencies contain at most `propext` and `Quot.sound`, with zero placeholders or custom axioms. General complex-spin, Haar and continuum arguments are written proofs. The upstream donor Lean projects were inspected and were not rebuilt. |

**Attribution.** The lead derived the physical cubic jet expansion, renormalization and angular estimate and checked the non-flat Wilson matrix. The direct calculation lane identified the double-EOM and local cubic constructions and supplied the finite moment certificate. The obstruction lane independently tested the cubic and found the initiating heavy thermal example. The thermal lane derived its exact symmetry selection rule and quantitative bound. The donor lane audited the pinned declarations and proved the center estimate. The Lean lane formalized the two algebraic modules. The reviewer separately checked the derivations, contributed the sharp twelfth-order test and replayed the proofs and programs. The parent research thread also supplied an independent lower-order angular-Ward reduction and highlighted the AP/P obstruction.

## Handoff

On the actual Ward-tuned mass, coupling and source-mixing history, one sufficient next input is a uniform estimate on (8)'s signed angular term along every plane-rotation orbit, with an explicit bulk error and a thermal/volume remainder. It must cover nonradial relative-coordinate tests, all fixed arities and actual physical contact choices. D10 must supply the common four-space distributional limit on the same history, with the specified spatial and temporal exhaustion, justified limit order and volume-uniform continuity. The local contact bounds and finite thermal obstruction require no D10 assumption. No score change is requested. [Frozen D10 acceptance](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/milestones/catalog.md#d10)

## Native follow-up: fixed-degree multipoint angular sector

On the same restricted signed mass window, arbitrary fixed scalar mass-source arity has superalgebraically small rotation defect for simultaneous SO(4)-invariant compact weights times relative polynomials of degree <=3. The rank-four residual has one extra proper-hypercubic tensor, with at most binomial(k+2,4) label moments. This does not establish unrestricted angular estimates or the interacting Ward trajectory. [Proof](multipoint_harmonic.md) · [Native independent review and replay](multipoint_review.md).

### Native strict-subpole continuation

[Bounded bare scalar source estimate](subpole_bare_scalar_angles.md): under the original strict-subpole logarithmic running the complete fixed-arity bare scalar kernel converges weakly to a deterministic constant kernel with arbitrary angular defect O(B0 beta^(-1/16)); no engineering a^-3 price. [Four-normal local contact](subpole_average_contact.md): the original thermal averaged intrinsic mass Hessian excess admits an isotropic local expansion with O(a²) rotation defect under the same strict-subpole input, but not its cyclic covariance. Both retained original signed normalization and were independently reviewed; [16 Lean declarations and exact check receipts](subpole_rotation_review.md). No D06 credit or tuned-trajectory result.

### Pair-weighted physically normalized local contact

[Nonzero spectator contact](spectator_contact.md) proves a bounded scalar plaquette pair-weighted intrinsic local contact on the actual strict-subpole trajectory after exact operator diagonal subtraction. The finite Spin(4)-invariant derivative coefficient has positive limit, error O(beta^(-1/16)+a²). This is not an arbitrary third derivative, full cyclic covariance, control of physical a^-3 fields, or tuned D06. [Independent native review/replay](spectator_contact_review.md).


## Full logarithmic mass Hessian frozen-loop rotation reduction (native research, Dec 3)

[Proof](frozen_loop_rotation.md) on the actual strict-subpole original signed law: the ordinary full two-mass Hessian decomposes, after frozen-lift marked comparison, into a direct fermionic loop and logarithmic diagonal contact, each isotropic up to O_P(a²β⁸), plus the exact unresolved scalar gauge covariance under the tagged all-AP mixture. No subtraction necessary for angular defect; no differentiation of the lift and no division on original singular backgrounds. [Separate review](frozen_loop_review.md); seven Lean4.36 scalar helpers and 27,582 exact finite tests. No tuned trajectory, complete D06 or score.


## Disjoint-collar reduction of the lifted mass Hessian gauge covariance (native research, Dec 3)

[Proof](disjoint_collar_covariance.md) uses actual positive strict-subpole lift, full alarm read collars, reset-based two-patch Schur determinant odds, and near-field hypercubic Taylor. With R=C_p β² the full signed H3 angular defect reduces up to O_P(a²β^16)+O(a^p) to unconditional covariance of bounded disjoint annular cylinders under the SAME tagged lift. No marginal mixing/decay follows. [Independent review](collar_covariance_review.md), eight Lean4.36 helpers and 5,269 finite exact fixtures. No new score.


## D06 focused attack: actual uniform-convexity obstruction and angular low-mode target (native research, Dec 4 Beijing)

[Actual collar Hessian obstruction](raw_link_convexity_obstruction.md): on the actual open all-mark flat branch, even after fixed-boundary rooted forest gauge fixing, a compact physical cheap mode has scaled Hessian Rayleigh quotient ≤C[β^-1+R^-2(1+(1+logβ)/β)+βe^-cN/β] at R=Cβ². Excludes uniform worst-exterior strong convexity in the stated metric; rare sector, not typical clean or actual mixing obstruction. [Independent review](collar_hessian_review.md), 7 Lean4.36 and 3,809 reported exact fixtures. [Actual Fourier low-mode target and auxiliary RP negative control](rp_angular_nonimplication.md): sufficient isotropic degree-2 contact residual o(a²), with exact anchor quadrature; finite range conditional independence, RP in all axes and hypercubic positive covariance alone do not imply this angular control, as an auxiliary non-Wilson Gaussian law demonstrates. [Independent review](rp_angular_review.md), 7 Lean4.36 and 1,405 exact fixtures. Continue true gauge-sector weighted/typical-region or low-momentum estimates, not full theorem or score.


## D06 focused attack round 2: actual unmarked small-plaquette nonconvexity

[Proof](unmarked_clean_nonconvexity.md) constructs a homogeneous noncommuting native background ε=dβ^-1/4 with internal W≥cε², all boxes unmarked and plaquette chords O(d²β^-1/2). With same held exterior, fixed direction3 tree forest and compact angle variation, true left-centered scaled negative-log conditional density has Rayleigh ≤−c d²β^-1/2, even including Pf and Haar O(logβ/β). Strict open clean branch, no probability-typical or arbitrary-chart assertion, no covariance claim. Stronger than flat all-mark collapse, eliminates uniform positivity from these raw conditions alone. [Independent review](clean_hessian_review.md), 5 Lean4.36 and 13,389 exact reported fixtures. No new score.


## Focused D06: diagonal reflection donor and actual finite obstructions (Dec 4 Beijing)

Audited [Qiu Nov26 donor](https://arxiv.org/html/2611.35889v1). [Conditional d4 angular extension](qiu_d4_angular_audit.md): axial+diagonal Stieltjes line restrictions give full angle rigidity; twice-subtracted positive UV growth <p² still sufficient; p² log powers permit only constant and cos4θ remaining per plane, simple anisotropic quartic single-pole ansatz excluded by opposite spectral signs. Prior auxiliary all-axis RP Gaussian fails diagonal K4 explicitly. Actual H3 physical normalization, diagonal RP and distribution contacts remain unpaid. [Review](qiu_angular_review.md), eight strict Lean4.36 helpers and 2,337 rational controls. [Actual finite open scalar diagonal RP counterexample](diagonal_open_scalar_obstruction.md): genuine 3⁴ all-open Dirichlet Wilson local action m=0, certified strict negative one-color 3-site reflected norm preserved by actual gauge integral at finite large β. Supplemental N16 all-AP identity background zero-sum seven-point strict-half negative interval; not integrated periodic or running continuum. [Review](diagonal_rp_review.md), five strict Lean4.36 helpers and independently reproduced exact integer/interval certificates. No contradiction to ordinary axis RP or continuum D06.


## Four-dimensional conditional subtracted spectral rigidity (focused Dec 4 Beijing)

[Proof](qiu_subtracted_borderline.md) completes the conditional quadratic-UV borderline left by the initial Qiu angular audit. For continuous B4 regular frequency density, positive twice-subtracted axial AND diagonal line dispersion and growth O(|p|² log^r|p|), shell pair harmonics classify C=c0(P)+Σ_{j=2}^4 c_j(P)e_j(p²). Triangular analytic recovery gives signed spectral boundary measures even with atoms; opposite axial/diagonal large transverse signs eliminate all nonradial measures, then affine rebase and UV remove remaining constants. Thus radial off zero. Not actual SYM line representation, full distribution/contact, spin or continuum gate. [Independent review](borderline_review.md); 13 strict Lean4.36 finite helpers and 3,273 exact integer controls. No score.


## Actual running microscopic diagonal reflection obstruction (focused Dec 4 Beijing)

[Proof and certificate](infinite_running_diagonal_obstruction.md): infinite free seven-point zero-sum reflected scalar Q in [−6505644833188574156816,−5362236610544032396816]/10²⁴ per color, by exact p4 integral, transformed analytic 3D Gauss bounds, exact Legendre roots/weights and outward kernel enclosures with rigorous signed summation budget. Actual original strict-subpole logarithmic AP/AP4 law fixed-displacement mass covariance converges to three times free via shifted-block B3, local lex/dilation B4, bounded B2, original rare marked comparison; hence Q_N eventually strictly negative on actual integrated signed running law. Microscopic positions shrink to zero physical separation, NOT continuum diagonal RP or tuned D06 refutation. [Independent review](infinite_rp_review.md), root exact certificate rerun and five strict Lean4.36 scalar helpers. No new score.


## Physical-scale D06: actual axial spectral supplier and separated source screening (Dec 4 Beijing)

[Signed scalar spectral bracket](signed_scalar_spectral_bracket.md): actual complete all-AP logarithmic mass Hessian with real and imaginary chessboard dissemination, exact rectangular bracket and Fourier extrema Hhat(k_pi)≤Hhat(k)≤Hhat(0). On strict-subpole H3, one-sided contact-subtracted residual Khat(k)−Khat(0)−b_N p²≤Cβ⁸|p|⁴+O(a^∞), insufficient two-sided angular bound. Actual finite axial positive Stieltjes shape from owner complete source transfer (zero mode separately); conditional physical twice-subtracted compactness at three positive sampled anchors and controlled UV/outer limit. Not diagonal positivity or common continuum. [Review](signed_scalar_spectral_review.md), 10 strict Lean4.36 helpers and 11,689 exact finite controls.

[Diagonal transfer and local conditional Wick screening](diagonal_transfer_screening.md): free full paired tangential-momentum scalar mode has nonreal parity-two poles, excluding simple selfadjoint diagonal reconstruction, not integrated theory. On original signed strict-subpole model, gauge-averaged complete collar-local conditional normal ordering gives every fixed-degree polynomially normalized separated product O(a^p) for all fixed p, and scalar reflected Gram vanishes after this prescribed subtraction. Ordinary mass Gram reduces to the gauge-only conditional-mean channel of the same lift; no actual diagonal RP for that channel or physical operator identification. [Review](diagonal_transfer_review.md), 6 strict Lean4.36 helpers and 1,353 exact finite controls. No new score.


## Actual gauge channel: smooth loop carrier and full diagonal boundary compression

[Tag-free scalar loop carrier](tag_free_scalar_loop_source.md): Chebyshev inverse polynomial of original unlifted D approximates q on common no-mark domain, global sup O(βn), n=ceil β³, bad comass error superpoly after a^-6 covariance price. Exact local closed paths, grouped complex link tube radius O(1/n) via exponential type, fixed ordered derivatives polynomial even for all-link shifts. Flat first derivative zero; coordinate-lasso gives all-field energy bound and exact local curvature-bilinear field-dependent coefficient row O(βn^13), explicit physical a times normalized curvature composite. Actual guarded axial reflection positivity for tag-free gauge-only source transfers to Ktag; diagonal and separated coefficient-dependent curvature covariance remain open. [Review](tag_free_scalar_loop_review.md), 9 strict Lean4.36 helpers and 19,884 exact finite controls.

[Full diagonal boundary kernel](diagonal_boundary_kernel.md): actual Pf/alarm crossed mixed odds localized to both diagonal cuts' R=ceil β³ strips, normalized relative error superpoly even rank V. Boundary Markov J_R on reflected conditional half means has precise B-only involution; genuine second-cut gauge-loop antisymmetric -1 eigenvectors, residual fiber contraction by 1−exp(−C N³ polylogN) but no physical damping. Source-compressed negative quadratic form at a^(6+p) precision needed; not global positivity. Pure Wilson pointwise-fixed-plane character kernel has nullspace, cannot directly absorb determinant correction. [Review](diagonal_boundary_review.md), 5 strict Lean4.36 helpers and 27,576 exact finite controls. No new score.


## D06 alternate ternary orientation and actual subcritical scalar variance

[Common-torus ratio3 tilted bare carrier](ratio3_tilted_pin.md): time-fixed proper ternary half-turn with invariant skew period Γ, exact original signed fine orientation isometry, common coarse ratio3 but Smith quotient Z3²×Z9, common symmetry full24/proper12 permits four parity-even gauge curvature coefficients and three ordinary vector kinetic coefficients. New normalized complete gauge-path Haar kernel, 81-point centered tilted cell with uniform all-field coisometric pin gap min(1/3888,α/4), complete signed Schur sources and uniformly local inverse. Flat massless outgoing Bloch kinetic and quadratic terms match centered aligned cube to O(p³). Public pure-gauge donor's comparison and joint induction remain unproved; this is a new finite tilted bare map, not the existing generated November recurrence or common effective law. [Review](ratio3_tilted_pin_review.md), 10 strict Lean4.36 helpers / 13,700 exact controls.

[Actual mass-selected extensive scalar variance](mass_selected_variance.md): exact original logarithmic mass derivative and positive spectral bracket, uniform strict-subpole endpoint one-point convergence, HS²/V=O(logβ+β²/V) direct-loop price. At least half any fixed interior mass strip has uniform all-f bare smearing covariance price O(a⁴β^15/16), and compressed diagonal source negative form same order. Original centered separated scalar reflected Gram vanishes at a^(-2+δ), δ>0, for one common selected mass and mass-average. At physical a^-3 still two powers missing, no Ward mass selection. [Review](mass_selected_variance_review.md), 5 strict Lean4.36 helpers / 37,063 exact controls. No new score.


### Actual conditional tangent comparison and scalar spectral tails (native Astra)

- [Tilted tangent mixture](tilted_tangent_mixture.md): original signed AP law on an explicitly shrinking fixed finite flat chart; normalized stiffness-βp path carrier has label-dependent variance, strict coarse plaquette moment ratio >5/3 against aligned =5/3 at any fixed finite noise retuning. No unconditioned/multiscale or physical D06 no-go. [Independent AI review](tilted_tangent_review.md), eight scalar Lean 4.36 helpers and 5275 exact controls.
- [Scalar spectral tails](scalar_spectral_tail.md): original signed all-AP positive axial Hessian at common strict-subpole selected mass/average; physical second divided difference reduces to positive s-weight; low/high tails vanish O(β^-η)/O(β^-2η), remaining middle weighted mass needs O(a²) (or o(a²)). No such middle estimate, zero-sector, tune or angular closure. [Independent AI review](scalar_spectral_tail_review.md), four scalar Lean 4.36 helpers and 2100 exact controls.


### Smooth tilted carrier and physical-clock scalar reader (native Astra)

- [Smooth tilted covariance](smooth_tilted_covariance.md): normalized mean-quaternion Haar density, global symmetry including M=0, fixed-chart Gaussian predictor. Actual common coarse coexact symbol has directional subleading C44 discrepancy; continuous additive noise cannot exactly match unchanged predictors. Positive finite nonlocal calibrated compact density matches nonzero coexact tangents, no local RG or physical claim. [Independent review](smooth_tilted_review.md), 8 Lean4.36 helpers and 7303 exact controls.
- [Scalar time moment](scalar_time_moment.md): positive actual signed axial second divided difference equivalent to midpoint-subtracted fourth-time moment. Common selected mass/average initial window through a^-1/2 β^(-15/64−η) vanishes O(β^-4η); actual long AP qpoly reader still unbounded by available estimates. [Independent review](scalar_time_moment_review.md), 6 Lean4.36 helpers and 6660 exact controls.


### Local improved comparison and original-law transverse scalar force (native Astra)

- [Local tilted improvement](local_tilted_improvement.md): positive finite-range transported-curvature difference comparator, signed local endpoint path correction and local SPD compact noise matching low-p coexact covariance to O(p²); ordered tangent curvature smears differ O(a_c²) original/comparator and O(a_c⁴) improved orientations. Actual nonlinear signed regulator comparison open. [Independent review](local_tilted_review.md), 9 Lean4.36 helpers, 2024 exact controls.
- [Scalar transverse force](scalar_transverse_force.md): original signed undivided Haar score, tag-free finite polynomial Pf force and product-Haar Poisson representative of admitted qpoly, both gauge-transverse gradients; exact long covariance replacement at full price with superpolynomial errors. No new density/E10 claim or transverse long covariance bound. [Independent review](scalar_transverse_review.md), 6 Lean4.36 helpers, 11363 exact controls.


### Actual nonlinear improvement admission and staple-centered scalar force (native Astra)

- [Nonlinear improvement admission](nonlinear_improvement_admission.md): original signed clipped law, deterministic local J≤cβ² terms all τ∈[0,1], linear J complete source derivative and fixed positive mass-probe price; actual global modified rectangular cubic action τ≤.08 strict angular threshold .50 including original −.48/β, via exact star curvature and forced box restore (no RP inheritance). Full global τ=1/physical covariance and tilted skew admission open. [Independent review](nonlinear_admission_review.md), 8 Lean4.36 helpers, 15839 exact counted controls.
- [Scalar staple center](scalar_staple_center.md): product Haar Poisson own-link derivatives improved, exterior Wilson center subtraction exact remote SD null, native joint six-face half-coupling gives absolute weak staple tail e^-3β. At β=4logN/K, entire weak sector physical long covariance error polyβ a^(12/K−6), K<2; K1 a⁶ polylog. Strong centered force remains unbounded. [Independent review](scalar_staple_review.md), 5 Lean4.36 helpers, 21244 exact counted controls.


### Actual conditional heat and exterior projection (native Astra)

- [Actual scalar conditional mean](scalar_conditional_mean.md): fixed-degree absolute cap selection, native Möbius compressed inverse and exact signed relative Pf polynomial, local Chebyshev endpoint and globally bounded deterministic exterior carrier. Full long reader replacement at polyβ a^(12/K−6), K<2; K1 a⁶ polylog. Exterior long correlations remain. [Independent review](scalar_conditional_mean_review.md), 5 strict Lean4.36 helpers, 17000 exact pointwise rank-Pf checks including negative/zero values.
- [Actual improved conditional heat](improved_conditional_heat.md): admitted τ≤.08 global modified rectangular law, exact uniform stiff good-fiber Laplace, masked resampling coefficient 3/(6+2.5τ), actual signed Zτ/Z0≤exp(−τV/8192). Raw global small-reweight and unchanged local gamma clock invalid; normalized physical equivalence remains unproved. [Independent review](improved_conditional_heat_review.md), 10 strict Lean4.36 helpers, 2117 counted exact controls. No score.


### Extensive sparse elimination and connected action source (native Astra)

- [Sparse scalar elimination](scalar_sparse_elimination.md): arbitrary deterministic extensive sparse pivots at spacing Cβ³, actual strict-subpole signed/absolute conditional joint law to product of true one-link marginals at exp(−cβ²), preserving exact untouched Pf polynomials incl cancellations. Actual local exterior carrier projection at full physical reader price polyβ a^(12/K−6). No induced exterior iteration/contraction. [Independent review](scalar_sparse_elimination_review.md), 5 strict Lean4.36 helpers, 163840 exact marked/matching controls.
- [Improved connected action source](improved_connected_action_source.md): genuine physical engineering-scaled bare interpolation X_f after identity centering has signed variance ≥c_f V/β⁴; actual normalized −∂τ〈X_f〉≥c_f V/β⁴. Native whole positive sparse fiber, exact Gaussian conditional covariance plus coupled Pf mixed-derivative row sum, no assumed product. Counterterms/mixing still required; no renormalized continuum inequality. [Independent review](improved_connected_action_source_review.md), 8 strict Lean4.36 helpers, 1516 exact controls. No score.


### Fixed finite-colour elimination and compensated pair source (native Astra)

- [Sparse finite-colour local certificate](scalar_sparse_finite_colour.md): cluster of ≤k for arbitrary fixed k sparse colours, exact original joint relative Wick, induced next-colour conditional factorization; local finite-net inverse residual certificate and absolute formal Pf factor, no weak staple cut; direct qpoly long reader superpoly for every fixed K at this layer. No unbounded depth or outer covariance contraction. [Independent review](scalar_sparse_finite_colour_review.md), 5 strict Lean4.36 helpers and 544090 exact residual/geometry controls.
- [Wilson compensated pair source](wilson_compensated_pair_source.md): optimal λ=5/12 actual one-link radial covariance gain O(√(logβ/β)+a); two temporal pivots separated 2 sites share exact improvement Hessian1/12, Wilson cross zero. Coupled actual pair heat and orthogonalized mark imply signed bare contact variance ≥cV/β⁴ even any bounded scalar λ. Full renormalization or separated continuum equality not decided. [Independent review](wilson_compensated_pair_source_review.md), 8 strict Lean4.36 helpers; 12 pair orientations, 2376 literal label checks, 8016 translated entries, 81 Gaussian and 3969 compensation controls. No score.


### Local complete Poisson mixing and physical exterior dependency (native Astra)

- [Actual local improvement Poisson mixing](local_gauge_poisson_source_mixing.md): whole stiff pure conditional S³ gap O(β⁻¹) via Lyapunov and local ball, actual local inverse Poisson mean projection, complete raw Haar–Berezin plus fermion force mark; masked min/thermal constant subtraction gives actual bounded disjoint connected source price O(√(logβ/β)). Exact finite full interpolation decomposition keeps weak bodies and contact derivatives; outer sums and physical normalization unpaid. [Independent review](local_gauge_poisson_source_mixing_review.md), 7 strict Lean4.36 helpers and literal192,289 square,2401 contact finite controls.
- [Physical exterior handoff](physical_exterior_handoff.md): exact remaining adequate physical long-reader norm (pointwise |C_N(h)|≲polyβ (1+d)^(-6−η) sufficient), separate midpoint slice, same-history retained variance and fast covariance input; live fixed-flat and conditional source donor limitations, existing sparse proof density ≤Cβ⁻¹². Method limitation, not global obstruction or D06 proof. [Independent review](physical_exterior_handoff_review.md). No score.


### Mesoscopic radial window and anisotropic exterior criterion (native Astra)

[Proof](near_angular_window.md): actual selected strict-subpole mass covariance Fourier sup and hypercubic jet cancellation pay every smooth scalar relative angular test inside radial fine-distance T~a^-1/2 beta^(-15/64-eta), error O(beta^-4eta). Far target only continuous nonradial weighted shell pairings; midpoint and volume remainder retained. Exact integer Fourier shell equality alone can fail in an exhaustion (24-direction auxiliary covariance, not Wilson). [Independent review](near_angular_window_review.md), six strict Lean4.36 finite helpers and 93 exact checks. No tuned mass or D06 score.


### Conditional borderline spectral angular rigidity (native Astra)

[Proof](qiu_subtracted_borderline.md): closes the prior Qiu conditional twice-subtracted p² log^r p angular gap: per-plane cos4 premise forces shell polynomial c0+c2 e2+c3 e3+c4 e4; axial positive cut measures and UV eliminate c3,c4, one transverse diagonal family removes c2. The actual Wilson scalar continuum spectral/diagonal/UV conditions remain unproved. [Independent review](qiu_subtracted_borderline_review.md), eight strict Lean4.36 algebra helpers and 2335 exact controls. No actual far covariance estimate or score.


### Actual gauge-marginal diagonal reflection counterexample (native Astra)

[Proof](gauge_diagonal_rp_heavy.md): finite even N>=6, beta=0 and heavy positive m, two mirror adjoint plaquettes sharing only a fixed-plane root. Full normalized original Majorana gauge marginal has centered reflected Gram -1/[24(m+4)^8]+O_N((m+4)^-10), with explicit conservative analytic sign bound. This is not a fixed-background fermion witness; it disqualifies automatic diagonal RP transfer to the integrated gauge sea at arbitrary parameters. No strict-subpole/guarded physical qpoly or continuum failure. [Independent review](gauge_diagonal_rp_heavy_review.md), six strict Lean4.36 declarations and 160 exact checks. No score.


### Actual all-high alias removal for a rational dense-generator rotation (native Astra)

[Proof](rational_alias_rotation.md): on original selected strict-subpole scalar history, axial positive spectral derivatives and tensor interpolation eliminate every nonzero reciprocal alias of the index-14 coincidence sublattice, even for the mesoscopic shrinking contact cutoff. A fixed SO(4)-dense generator with hypercube reduces the physical defect to actual matched signed covariance differences on guarded common sites; those differences, D10 limit and complete sources are unproved. [Independent review](rational_alias_rotation_review.md), eight strict Lean4.36 helpers, 46,272 exact controls. No score.


### Ternary cylindrical alias removal along a joint growing-box geometry (native Astra)

[Proof](ternary_cylindrical_alias.md): index-3 rational rotation fixing one coordinate, transverse cubic-jet cancellation pays a thin cylinder rather than an origin ball; three high-axis interpolation plus vanishing transverse Fourier moments removes its partial-high reciprocal aliases. Uniform compact-test argument applies to actual independently selected strict-subpole masses on a=(36·3^n)^−1, P=3^n, N=36·3^(2n), not the owner's m=0 hierarchy. Remaining matched covariance difference open. [Independent review](ternary_cylindrical_alias_review.md), ten strict Lean4.36 helpers, 74,658 exact controls. No score.


### Actual Haar graph limit for unrenormalized Wilson cylinders (native Astra)

[Proof](haar_ball_wilson_graphs.md): symmetric auxiliary radius O(β^-1) Haar balls preserve the original signed fine-history marginal; native safe anchor gap, sparse CT determinant factorization and uniform minorization contract any fixed nontrivial irreducible holonomy matrix coefficient across many private links. Every fixed polygon graph has independent Haar segment limit, including rotations and arbitrary fixed continuous bounded cylinder functions; independently smeared polynomial labels have O((aβ³)^2) error plus superpoly. Applies on the owner's exact m=0 joint growing sequence, so its restricted bounded spatial Wilson-cylinder D08 OS history completion is vacuum-only (rank one); not a claim of full theory triviality or tuned-source rotation. [Independent review](haar_ball_wilson_graphs_review.md), seven strict Lean4.36 helpers and 2,694 exact finite controls. Actual physical qpoly far angular covariance remains open. No score.


### Source-weighted entire raw coarse skeleton projection (native Astra)

[Proof](coarse_skeleton_scalar_projection.md): uniform all-irrep Haar-ball contraction in TV on the actual signed fine history, simultaneously for the entire growing raw straight-holonomy coarse grid ell~a^(-theta), 0<theta<1. Arbitrary bounded measurable skeleton tests factor from fixed local qpoly and original fixed-degree mass marks, even engineering normalization. On the same positive lift the retained conditional means are superpoly small; the original qpoly covariance persists within the conditional fibers in L1, not eliminated. Does not identify raw straight skeleton with native RG retained field or prove physical angular cancellation. [Independent review](coarse_skeleton_scalar_projection_review.md), eight strict Lean4.36 helpers and 38,459 exact controls. No score.


### Thin-capacity obstruction for the actual raw coarse skeleton fiber (native Astra)

[Proof](raw_skeleton_capacity.md): at the actual original positive flat field on the selected nonzero negative strict-subpole masses, a transverse zero-mean real subspace of dimension of order N^3 ell^(-9/2) fixes every raw line product exactly. Including the original Pfaffian Hessian, its potential-Hessian Rayleigh absolute form is bounded by C beta^8 ell^-3 + superpoly, hence o(beta/ell²), excluding uniform raw cell-scale potential stiffness even with inverse-polylog slack. Not a conditional Haar Poincare result, typical-field mixing obstruction, physical covariance lower bound or native RG counterexample. The separate November QCD source audit identifies its nontrivial all-derivative-label collinear Ward premise. [Independent review](raw_skeleton_capacity_review.md), nine strict Lean4.36 helpers and 325,992 counted exact controls. No score.


### Actual positive finite-range log action and common commuting source generator (native Astra)

[Proof](tag_free_log_gibbs.md): literal native paired-singular-value comass clipping, monotone trace-log Taylor polynomial of degree d~beta^4, all-field upper envelope and good-field relative approximation give a strictly positive tag-free Gibbs law on the original gauge links, with full signed variation error exp(-c beta²). Exact all-real-seam equality and finite complete link range 2d+O(1). All fixed-degree full-lattice commuting compatible bilinear source derivatives (including physical mass profiles, coincident contacts and arbitrary bounded gauge spectators) transfer at inverse-polynomial complex radii by analytic Pfaffian branch and all-field Cauchy/rare-comass bounds, with no division on singular original fields. Exact conditional independence of separated active regions transfers in averaged L1 to the original positive lift; retained conditional means covariance remains unpaid. Not uniform native RG admission, exact RP, complete graded hierarchy or tuned D06. [Independent review](tag_free_log_gibbs_review.md), nine strict Lean4.36 helpers and 39,258 counted exact controls. No score.


### Range-compressed positive log action and actual auxiliary fast relaxation sector (native Astra)

[Proof](compressed_gibbs_heatbath.md): exact Chebyshev/binomial grouping of the monotone trace-log approximation gives a positive tag-free original source generator of complete read range O(beta² log beta), while preserving signed variation and all fixed-degree compatible commuting source jets superpolynomially. An actual finite-speed conditional heat-bath process on this representative pays the whole fast relaxation contribution to the physical two-mass angular defect (O(beta^-4eta) plus earlier contacts and superpoly), reducing it to a weighted nearly-harmonic slow spectral sector, λ=O(a^1/2 polylog). Not a physical transfer Hamiltonian, gap/mixing result or proof that the slow angular covariance is small. Literal bare T's absolute row norm exceeds one even at the flat field, so the November different assembled-window weighted Schur hypothesis still needs proof. [Independent review](compressed_gibbs_heatbath_review.md), nine strict Lean4.36 helpers and 5,395 counted exact controls. No score.


### Exact parallel-block spectral filter and first-order global Poisson target (native Astra)

[Proof](parallel_block_poisson.md): on the actual compressed positive Wilson representative choose symmetry-averaged parallel separated active cubes. A finite-degree Chebyshev filter has exact high-pass covariance support through divisibility by the conditional block generator. This pays the whole fast physical angular sector and confines the remaining weighted auxiliary band to O(a polylog) at b~r (not a physical Hamiltonian). Actual guarded source conditional-center projection and block fluctuation costs are bounded by δ M; across dyadic shells one globally priced first-order Poisson coboundary suffices. Uniform all-exterior one-link Poincare from finite rank fermion log tilt gives a genuine local elliptic inverse, not the missing global solution; worst-exterior raw TV Dobrushin row sum≥2−o(1). New D09 bounded Wilson cylinders do not supply microscopic mass-source estimates. [Independent review](parallel_block_poisson_review.md), 9 strict Lean4.36 helpers, 14,962 counted exact controls. No score.

### Source-specific Gaussian Poisson benchmark and actual block boundary-response target (native Astra)
[Proof](gaussian_block_poisson_benchmark.md): actual local flat mass-score Hessian has exact per-direction/color constant annihilation and two low-momentum factors. In an explicitly separate regularized Gaussian reference, the same parallel block conditional projections act on Wick second chaos; the Dirichlet factorization pays the noncommuting inverse-norm obstacle, giving a polynomial-logarithmic global Poisson price for this actual source's quadratic Taylor term in four dimensions. This does not compare the nonlinear measure or establish physical decay. In the actual positive Wilson representative, the centered contributions on guarded blocks disappear from the exact far covariance, leaving the true held-collar means; uniform conditional interior mass-score/boundary-force response decay with exponent p>6 would suffice for the full angular price. The actual mixed response remains open. [Independent review](gaussian_block_poisson_review.md), eight strict Lean4.36 helpers, 1,677 exact controls. No score.
