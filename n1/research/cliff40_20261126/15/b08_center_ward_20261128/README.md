# Exact center average for the separated Wilson Ward currents

Li Botao, human operator. OpenAI Codex, derivation and implementation.
Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), task cliff40-15, original Wilson–Majorana B08.3, 28 November 2026 in Los Angeles. Input `6e6b8a885167a7d4005d531344b4b8f713c34380`. The open estimate is the orientation of the two separately integrated currents at the prescribed masses.

Take the [original clover and action](../../../stage30_20261124/wilson/ward/current_and_ward.md), with periodic links, antiperiodic temporal gluino, the entire signed Majorana measure and the full spinor probe. Here $N$ is the period, $3\mid N$, $N\ge36$, and the centered sink times are $t=N/3$ and $t\pm1$. The identities apply at the physical $\beta=4\log N$ and throughout the original mass cap. The raw Berezin identities apply to all real masses.

## Physical transfer energies and the Ward sign

On compatible even mesobox tilings the physical even-to-odd energy difference satisfies $\liminf_N\beta[\log(\Lambda_+/\Lambda_-)-m]\ge b_{\rm pole}$ uniformly for $-b/\beta\le m\le0$, each fixed $b<b_{\rm pole}$. At $m=-12/(25\beta)$ the scaled lower limit exceeds $21257112/10^7$. Changing any of the three spatial spin signs changes the ground energy by at most $e^{-\kappa\beta^2}$ for some $\kappa>0$. All source bounds include the physical Pfaffian zeros. [Derivation](physical_period/subpole_winding.md) · [Independent review](reviews/subpole_winding_scope.md)

At $m=1/2592$ the original two-history numerator and determinant are positive at every diverging separation $u\le\beta^p$ for fixed $0<p<1/352$. The minority spin plane satisfies $G_{\sigma,22}(N/3)\le C_m g^2 N^{-1}(1+m+1/(4\beta))^{-N/3}$. Its size relative to the dominant plane at this separation remains open. [Positive-endpoint review](reviews/positive_endpoint_window_scope.md) · [Minority susceptibility](reviews/critical_spin_susceptibility.md) · [Time-sheet filters and exact certificates](reviews/positive_threshold_transfer_filter.md)

## Second October blocking step on individual fine fields

At fixed convolution order $J$ and a viable choice of cutoffs, the conditional mean second lift is uniformly positive on every fine input. The explicit lower bound at $J=4$ is $1/3924149630400$. At physical outgoing stiffness, the sampled second lift itself has a cutoff-independent lower bound outside an event of probability at most $N^{-p}$ for any prescribed $p>0$, uniformly in the fine field. This includes negative masses tending to zero. For a parallel neutral colour with positive contractible orientation, the stronger floor $1/72+1/50000$ holds for the mean at $z\ge339/100$. For nonnegative bare mass, every positive inverse moment of the sampled matrix is bounded under the full outgoing law. [Inverse moments](physical_period/second_inverse_moments.md)

The two integrated Ward endpoint signs remain open. [All-field mean](physical_period/fixed_input_parallel_section.md) · [Sampled lift](physical_period/sampled_second_lift.md) · [Neutral comparison](reviews/parallel_color_gap.md) · [Signed endpoint scope](reviews/physical_endpoint_cumulants.md)

At any fixed number of ratio-three steps, the genuine sampled joint matrix has uniform inverse moments for nonnegative bare mass. Clamping the final fermion gives exponentially decreasing absolute separated source coefficients at the running negative mass, uniformly in the fine input. The constants may depend on depth. [Finite-depth calculation](physical_period/fixed_depth_october.md) · [Independent source-weighted sign comparison](reviews/finite_depth_joint_source_caps.md)

On the full negative test interval $-12/(25\beta)\le m\le0$, every compatible factor-three depth has a positive signed clamped partition at sufficiently large cutoff under the specified logarithmic stiffness assumptions and clover-slice pins. On growing prefixes a quantitative gap also holds at fixed fine input outside the stated rare outgoing histories. The proof follows the October minimizing frame on its actual branches. Its transverse commutator lemma compiled against the clean and release libraries. [All-depth signed estimate](reviews/all_depth_clamped_forest.md) · [Predictor proof and depth range](reviews/transverse_predictor_at_growing_depth.md) · [Separated clamped sources](reviews/growing_depth_source_locality.md) · [Lean receipt](transverse_feedback_receipt.json)

Restoring the terminal fermions requires the history's vacuum factor as well as its propagator. A finite sum of terminal trace powers and clamped propagators, with local mass-bonus insertions at the negative endpoint, approximates both unrestricted physical Ward products to $o(e^{-aN/\beta})$ for each fixed $a>0$. The approximation retains singular bare fields. The signs of the integrated approximants remain open. [Truncation bounds and finite Wilson check](physical_period/terminal_restoration.md) · [Independent restoration review](reviews/clamped_vacuum_restoration.md) · [Integrated mixed-layer sources](reviews/integrated_odd_sources_at_depth.md) · [Fixed-field obstruction](reviews/physical_ward_terminal_integration.md)

The recovered Wilson self-energy coefficient lies strictly between $6514278/10^7$ and $6514296/10^7$ by exact integer cubature. Its cancelling bare mass at one loop is below the running test mass $-3g_N^2/25$. On the actual signed thermal measure, the local double-amputated mass can be reduced to $o(g_N^2)$ along a compatible sequence approaching the pole coefficient. The separate two-history Ward mass at time $N/3$ still needs its own estimate. The physical vacuum and source restoration now applies at every fixed strict subpole margin and $L\ge6\lambda$ on the stated even mesobox tilings. [Coefficient and cluster replay](physical_period/one_loop_mass.md) · [Signed local mass derivation](reviews/one_loop_thermal_scalar.md) · [Contact transfer](physical_period/terminal_restoration.md#restoration-up-to-every-fixed-strict-margin-below-the-one-loop-coefficient)

On the complete hot period-45 time orbit the physical numerator is strictly positive at both running test masses, and both denominators are negative. Adding probability between $109/1000$ and $110/1000$ to sampling origin zero gives the unique negative-endpoint numerator crossing as that probability changes. [All 162 origin pairs and averaging proof](physical_period/running_time_orbits.md)

On the hot period-45 origin-zero tube of chord radius $2^{-70}$, the unique Ward zero lies in $(89975,89987)/10^7$, above the original cap. [Exact four-field replay](physical_period/wide_mass_root.md)

## Integration over eight incident links

At a marked vertex $x$, multiply the eight incident links independently by signs $z_{+\mu},z_{-\mu}$ in the center of $SU(2)$. An incoming link and its inverse receive the same sign. Each affected plaquette contains $x$ and uses exactly two of those links. The 24 affected plaquettes correspond bijectively to unordered pairs of signed directions on different axes. For a leaf $p$, write $z_i,z_j$ for the signs on its two links incident to $x$. Put $h_p=\operatorname{tr}_{\mathbf2}(U_p)/2$, the original scalar in the Wilson weight. Then

$$
 h_p\longmapsto z_i z_j h_p,\qquad
 U_p-U_p^{-1}\longmapsto z_i z_j(U_p-U_p^{-1}),\qquad
 D_W(m;zU)=D_W(m;U).
$$

Haar invariance and the positive Wilson weight give the following conditional average on this finite orbit. Every sum over $z$ uses counting measure with $z_{+0}=1$. Reversing all eight signs preserves every summand, giving $2^7=128$ terms. Define $H(z)$ to be the part of the Wilson trace sum meeting $x$:

$$
 H(z)=\sum_{\substack{p\ni x\\\mathrm{plaquettes}}}h_p z_i z_j,\qquad
 \mathbb E_x f=
 \frac{\sum_{\substack{z:z_{+0}=1\\\mathrm{signs}}}e^{\beta H(z)} f(zU)}
      {\sum_{\substack{z:z_{+0}=1\\\mathrm{signs}}}e^{\beta H(z)}}.
$$

Fixing one sign in this formula requires $f$ to be invariant under the common reversal. The bare clover, the Ward sources used here and functions of the plaquette signs have that invariance. For a general marked observable sum all 256 configurations. The physical partition function retains its original normalization. The exact conditional clover in plane $\mu\nu$ is

$$
 \mathbb E_x F_{\mu\nu}(x)=\frac18
 \sum_{\substack{p\in\mathrm{clover}_{\mu\nu}(x)\\\mathrm{oriented\ leaves}}}
  (U_p-U_p^{-1})\,
 \frac{\sum_{\substack{z:z_{+0}=1\\\mathrm{signs}}} z_i z_j e^{\beta H(z)}}
 {\sum_{\substack{z:z_{+0}=1\\\mathrm{signs}}}e^{\beta H(z)}}.
$$

For any sink site $x$ and the probe site $y$ in one separated term, no plaquette contains both. The local actions and the two sign laws factor. The complete Berezin coefficient after extracting the two clovers is invariant term by term, also at a Wilson zero. Thus replacing the two clovers by their respective conditional averages preserves **each of the six raw integrated amplitudes**. Linearity gives the two centered translates with their original signs and the spatial sum. In $P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2$ and in $\widehat\delta=\widehat c_1\widehat\tau_2-\widehat c_2\widehat\tau_1$ the two factors still have independent histories. Conditioning uses the positive gauge Wilson weight with the signed polynomial in the integrand. A reweighting proposal depending on fundamental clovers requires its own likelihood ratio.

## A relative second-moment bound for the full Ward numerator

Use the normalized pure Wilson gauge law as the sampling law and the original raw signed Berezin polynomial as the observable, up to its common gauge normalization. Its second moment exists by compactness. Take any complex linear combination $f$ of the six full raw integrands on one history, with the common point probe. All sink sites and both separated shifts lie beyond the probe star. With uniform counting probability on its 128 signs, denoted by $Q$, one has $\mathbb E_Q f=0$, since each probe leaf contains two distinct signs. Under the conditional Wilson probability, denoted here by $p$, the density of $Q$ with respect to $p$ is $dQ/dp=(\mathbb E_Q e^{\beta H})e^{-\beta H}$. Hence $f$ is orthogonal in $L^2(p)$ to $dQ/dp$, and projection of the constant function gives

$$
 |\mathbb E_p f|^2\le
 \left(1-\frac1{(\mathbb E_Q e^{\beta H})(\mathbb E_Q e^{-\beta H})}\right)
 \mathbb E_p |f|^2.
$$

The difference $H(z)-H(z')$ uses only edges crossing the cut defined by the relative spins. On eight vertices a cut has at most $4\cdot4=16$ edges. Since $|h_p|\le1$, the range of $H$ is at most $32$. For a positive random variable $a\le X\le b$, the inequality $X+ab/X\le a+b$ gives $\mathbb E X\,\mathbb E(1/X)\le(a+b)^2/(4ab)$. Apply this with $X=e^{\beta H}$ to obtain

$$
 |\mathbb E_p f|^2\le\tanh^2(16\beta)\,\mathbb E_p|f|^2.
$$

The full two-history integrands for $P$ and $\widehat\delta$ have zero uniform mean in **each** probe star separately for every choice on the other. Applying this bound successively on the independent stars gives the relative factor $\tanh^4(16\beta)$ for the second moment of their conditional means. Averaging over the remaining gauge variables preserves the inequality. This is an unconditional comparison of second moments of these estimators. The subtraction of the squared mean in a variance uses exactly the same mean before and after projection. A site-by-site replacement of both endpoint clovers in the spatial sum is unbiased by the preceding section. A variance comparison for arbitrarily many different sink conditionings would require an additional argument. On the physical sequence the displayed factor tends to one.

## Taylor coefficients of the complete original integrals

The [prior calculation](../b08_actual_signal_20261128/genericity/actual_resultant_route_audit.md) gives the vanishing constant and linear coefficients. Write $\widehat\Phi$ for any one of the six unnormalized readouts. With $6N^4$ plaquettes the original gauge weight is $e^{-6N^4\beta}\exp(\beta\sum_p h_p)$. In the equations below, take any term of the original clover-pair expansion, with leaves $p,q$. Keep its complete Berezin and spinor coefficient, both leaf matrices with their original factors $1/8$, and the normalized Haar integrals. Multiply this integrand by the following scalar to obtain its contribution to the indicated Taylor coefficient of $e^{6N^4\beta}\widehat\Phi$:

| Degree in $\beta$ | Multiplier under the original Haar integral |
|---:|---|
| 0, 1 | $0$ |
| 2 | $h_p h_q$ |
| 3 | $0$ |
| 4 | $h_p h_q\left(\frac12\sum_{r\ {\rm plaquettes}}h_r^2-\frac13(h_p^2+h_q^2)\right)$ |

Indeed, individual Haar center flips require every link to have even incidence in the two source leaves and all inserted action plaquettes. If $p$ is absent from the odd action plaquettes, its four boundary edges require at least four other distinct faces, since any other elementary face shares at most one edge with $p$. Covering the distant $q$ requires at least one additional face. The same argument applies to $q$. Through order four both must therefore occur with odd multiplicity. The remaining at most two odd faces would need identical boundaries, which forces them to be the same face. Expanding the exponential now gives the table, including the factorials $1/3!$ for repeated marked faces and $1/2!$ for a repeated spectator. In degree two the resulting dressed leaf can equally be written using

$$
 h_p(U_p-U_p^{-1})=\tfrac12(U_p^2-U_p^{-2}).
$$

This identity follows from $U_p+U_p^{-1}=2h_p I$. Thus the entire degree-two integrand descends to adjoint link variables at every mass. Restoring the original constant in the action gives $[\beta^3]\widehat\Phi=-6N^4[\beta^2]\widehat\Phi$.

There is an exact parity constraint at higher orders. In any surviving monomial the face multiplicities mod two, including both source leaves, are a closed two-chain on the periodic lattice. Project onto each coordinate two-torus over $\mathbb F_2$. Parallel faces map to faces, the other orientations collapse, and the resulting chain has zero boundary. Neighboring projected face coefficients are therefore equal. For even $N$ the number of odd faces in each orientation is even, so $e^{6N^4\beta}\widehat\Phi$ is even in $\beta$. The Taylor series is entire at fixed $N$ because the action is bounded on the compact domain. For odd $N$, an odd number of faces requires one projection to occupy all $N^2$ squares. With $k$ action insertions there are at most $k+2$ odd faces. All odd coefficients with $k+2<N^2$ consequently vanish. These identities also hold when an individual surviving integral is itself zero.

## October push and scope

In the [recovered October marked integral](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e0e4f72639e84002fb0f0be4a149721ce29d8c09/n1/research/october_ym_majorana_20261124/october/OctoberMarkedPushIntegral.lean), the pullback of a bounded outgoing mark $\varphi$ is $\int\varphi(V)\,S.\mathrm{density}(\beta,U,V)\,dV$. For an outgoing unit mark, this is one and all formulas above apply unchanged. For a general mark the exact local summand contains its pullback evaluated at **the same signed fine field** $zU$ as the incoming Ward source. The finite average acts on that product; normalized October push conserves its integrated weight. This gives an implementation on the recovered kernel without any center-invariance assumption on its prediction.

The uniform estimates needed for the endpoint signs involve first moments on $\beta=4\log N$. Their sign and admissibility at a crossing remain open. The Taylor identities at zero and the physical second-moment comparison give no new map credit.

[Static-line calculation and uniform growing-band estimate](mass_coefficients.md) · [Degree loss and resultant divisibility](resultant.md) · [Independent center-average review](reviews/scope.md).

[Finite-mass calculation at both endpoints](cartan_fields.md) · [Physical sign scope and weak-field review](reviews/cartan_fields.md). Both signs of each original two-history integrand occur on open sets arbitrarily close to the identity. A regular zero at zero mass is explicit for the stated restricted measure. The full Wilson integral still requires an orientation estimate.

[Continuous probe-link integration](reviews/angular_variance.md) gives an 81-evaluation estimator of the complete finite-mass Ward readouts. On each probe bond the signed polynomial has Fourier degree at most five. The original signed first moment also has a representation using only odd harmonics of orders one, three and five. The relative second-moment saving at the prescribed coupling is bounded below by a fixed positive constant times $(1+24\log N)^{-10}$. The same per-link degree improves the existing separated-current decay constant at zero mass by the exact factor $16547538010112/14641$. [Implementation](angular_ward.py) · [Executable checks](verify_cartan.py)

[Exact leading volume rate of the positive and negative parts](absolute_weight.md). For both integrands and both prescribed endpoint masses, the logarithm of each part divided by $N^4\log\log N$ tends to $-9$. After physical normalization each lies between $e^{-CN^4}$ and $e^{CN^4}$. Their separate volumes and the common plaquette-action window still leave the integrated orientation open.

[Cost of the independent temporal-plaquette sampler](proposal_cost.md). At either endpoint its relative variance for each sign part is bounded above and below exponentially in the four-volume. The lower bound comes from spatial plaquettes in the action range carrying the physical integral. The full endpoint sign still needs a separate estimate.

[Side-six endpoint pilot](endpoint_pilot/README.md). At the two cap endpoints and zero mass, the separate 48-hot and 48-cold chain groups gave negative empirical Ward numerators and denominators in each common window. The final-window hot and cold numerator magnitudes differed by a factor exceeding 82. The required period family begins at 36.

## Physical periods and the complete signed law

The [periods 36 and 39](physical_period/README.md) have certified fixed-field Ward signs at both endpoint masses, and a spatial holonomy bound valid over every temporal replacement on four sampled spatial fields. The [conditional temporal marginal](physical_period/temporal_marginal.md) has a positive signed density on a shrinking negative running-mass interval. The [two-history sampling theorem](physical_sampling.md) gives simultaneous additive accuracy for the original signed curves and an exact underflow threshold in the positive-reference units. The integrated endpoint signs and admissible tuning remain open.

The [unrestricted moment calculation](ward_gram.md) bounds all directions of the Ward numerator, determinant and vacuum covariance throughout the mass cap, including zero. The [sign-part estimates](averaged_sign_parts.md) include spacetime source averaging and terminal October observations. [Independent covariance review](reviews/ward_gram.md)

The [signed center comparison](separated_center_sources.md) bounds the connected center error in the unrestricted physical numerator and determinant by a logarithmic rate of $-16/K_0$ at Ward separation, throughout the stated signed mass window. The [free-boundary calculation](local_center_sources.md) replaces the two clovers by explicit functions of adjoint links in disjoint boxes. For radii $\lceil N/\sqrt{\log N}\rceil$ the normalized error decays faster than $e^{-cN}$ for every fixed $c>0$. [Independent center-surface and local-Gibbs review](reviews/canonical_adjoint_lift.md) · [Signed sources, mass derivatives and negative-endpoint obstruction](reviews/tilted_absolute_sources.md)

The [center-flux comparison](center_flux.md) represents the original periodic measure using all closed plaquette signatures and a single mass-independent test on adjoint links, with signed-normalized error of upper rate $-4/K_0$ in units of $N^2\log N$. [All 64 twisted sectors](reviews/twisted_sectors.md)

For a source-centered terminal October plaquette, the [full ancestry calculation](reviews/october_local_plaquette.md) retains the original shared tags and the actual low-frequency prediction. On compatible fitted cutoffs the event that the output half-trace is nonnegative has positive signed normalization, and both physical Ward products admit a joint local evaluation with logarithmic upper rate $-3/(2K_0)$ in units of $N\log N$.

At sufficiently large cutoffs the [October forest calculation](forest_center_window.md) extends the unrestricted center comparisons to $m\ge-3g_N^2/25$ within the physical mass cap. The earlier October result covers the ordinary bare and clamped mass exclusion on this interval. The [24-plaquette calculation](plaquette_star_window.md) gives direct control under arbitrary signed or deleted plaquette couplings, for each absolute minor or source comass, at $m\ge-g_N^2/720$. [Exact star calculation](check_plaquette_star.py) · [Independent review](reviews/plaquette_star_window.md) · [Clamped proof](reviews/funded_star.md) · [Fractional-tilt review](reviews/deep_sparse_forest.md)

The normalized [central-slice full-current overlap](reviews/buffered_current_overlap.md) is at least $(3/8)e^{-8\beta}$. A separate [complete thermal-transfer calculation](physical_current_floor.md) proves $\liminf N^{-4}\log\inf_m c_2(N/3)\ge-740$ on the full mass cap. In the positive slice law of that current the three-plane magnetic clover Gram matrix has all eigenvalues between $b/\beta$ and $B/\beta$ outside a set of exponentially small spatial-volume probability. At period 39 the [two measured orbit pairs](physical_period/physical_mass_transversality.md) have positive-denominator crossings throughout the mass cap on the stated restrictions.

At any fixed retained cutoff of the selected October calendar the [charge-stripped signed terminal precision](funded_terminal_precision.md) differs from the signed mean inverse contact by $O(\log N/N)$ in operator norm. Its least Hermitian eigenvalue has lower limit at least $2\ell/3$, where $\ell$ is the last block factor. [Independent cofactor derivation](reviews/funded_terminal_precision.md)

The [full signed magnetic selfcorrelation](magnetic_spectral_window.md) at separation $t=N/3$ is at least $c\beta^{-1}N^{-10t}$ on the entire mass cap. A finite-link approximation to the ordered magnetic vertex puts a fixed positive fraction of its actual thermal weight in $\lambda_s/\lambda_r\le N^{10}$. The [kinetic spectral calculation](reviews/kinetic_lower_scale.md) gives upper and lower bounds of order $1/\beta$ for the complete-current squared one-link transport error. [Ordered CAR identity](reviews/ordered_magnetic_norm.md)

On the [October forest mass interval](magnetic_spectral_window.md#constant-transfer-ratio-in-the-october-forest-interval) the same magnetic selfcorrelation is at least $c\beta^{-1}e^{-Ct}$ at $t=N/3$. The unrestricted local adjoint clover integral now has a controlled relative error and is strictly positive there. [Signed Casimir proof](reviews/forest_magnetic_propagation.md)

The [complete-current commutator estimate](reviews/complete_commutator_propagation.md) gives $c_2(N/3)\ge c(N^3\beta^6)^{-1}\exp[-3N\lceil200\log N\rceil]$ on the whole signed mass cap. The [two-source calculation](electric_magnetic_gram.md) bounds the least eigenvalue of the original electric–magnetic Gram matrix and the relative centered time-difference norm. On the October forest interval at $\beta=4\log N$, one may retain only $206N$ plaquette-sign differences in total from a maximizing lift with exponentially small relative error for all source directions. [Total-area proof](sparse_center_current.md) · [Distinct AI scope review](reviews/complete_current_propagation_review.md)

The [period-42 calculation](physical_period/physical_orbit_measure.md#the-complete-cold-orbit-at-period-42) gives $-121/1000<P/\widehat\delta<-111/1000$ on the full sixteen-sweep cold translation orbit over the entire mass cap. The sign of the unrestricted Ward numerator remains open.

For the [sharper electric–magnetic estimate](sharper_current_window.md), the upper rate of $-\log c_2(N/3)$ in units of $N\log N$ is $42$ on the full cap and $18$ in the forest interval. At the original $\beta=4\log N$, retaining $11N$ sign-disagreement faces per history gives errors in **both signed Ward polynomials** with upper rate $-5/2$ relative to $c_2(N/3)^2$. All adjoint gauge fields and both independent histories remain integrated. The [October observation lemma](OctoberObservedCurrent.lean) compiled identically against both recovered library builds. [Build record](observed_current_receipt.json)

The [thermal column calculation](reviews/forest_current_columns.md) reduces the negative logarithmic rates of the complete current and the least electric–magnetic Gram eigenvalue to $18$ throughout the mass cap and $6$ on the October forest interval. There $4N$ center disagreement faces suffice for both signed Ward products with relative error rate $-2$ in units of $c_2(N/3)^2$. [Distinct scope review](reviews/forest_current_columns_scope.md)

The [full signed Ward integral](signed_ward_layer_integrals.md) admits a total-degree polynomial on each temporal and spatial layer throughout $|m|\le1/2592$. At degree $\lceil48N^3\log N\rceil$ the current-relative error rate is at most $24-48\log2$ on speed $N^3\log N$. A separate whole-torus truncation controls the joint signed measure of any two observed October histories. The [one-step product inequality](OctoberIndependentWard.lean) compiled against the clean and release libraries. At period 42 the cluster data certify a negative quotient over the physical open cold/hot event, with 1000 unrestricted temporal hot links, for the entire mass cap. [Unrestricted integral review](reviews/full_cap_layer_haar_review.md) · [Restricted physical measure](physical_period/physical_orbit_measure.md#positive-haar-event-at-period-42)

On the same forest interval the original magnetic selfcorrelation has a strictly negative centered first difference. Its sign persists after restriction to $\lceil N/\sqrt{\log N}\rceil$ total center-disagreement faces. The complete Ward numerator still contains signed electric–magnetic terms. [Spin readouts and centered magnetic differences](reviews/ward_spin_readouts.md) · [Scope review](reviews/forest_current_columns_scope.md)

At each fixed $3\mid N$, $N\ge12$, the [compact Wilson calculation](reviews/ordered_electric_excess.md) proves strict negative sign of the original mixed electric readout $\tau_1$ on the entire cap at sufficiently small positive coupling. It excludes a simultaneous Ward numerator and determinant zero there. The required positive-coupling neighborhood depends on $N$. The [cluster pairing test](physical_period/origin_pairing.md) also detects a sign reversal at the prescribed coupling on measured fields: forcing the same time origin with probability $1/200$ changes the numerator sign at period 36 throughout the cap. The original two-history law uses independent origins. [Distinct weak-coupling review](reviews/compact_derivative_comparison_scope.md) · [Independent replay](reviews/origin_pairing.md)

## Physical cap and weak-coupling threshold

At the prescribed $\beta=4\log N$, the sharp directional action rates now apply separately to the positive and negative parts of each **original point-probe** Ward kernel, with both independent histories integrated. They also apply after the specified October coarse observations. Omitting any pair whose links in one entire plane orientation have folded plaquette action at most $2^{-48}N^4/\beta$ costs at most $2^{-3N^4}$ in the two normalized products combined. The exact full-staple quadrature eliminates $N^4$ gauge links at even period. Evaluating the retained signed difference is still required. [Directional action and October comparison](directional_action.md) · [Exact integration](plaquette_packing.md) · [Finite action bounds](small_action_exclusion.md)

In the ordered weak-coupling limit the full Ward quotient at the two bare endpoints has opposite signs with magnitude exceeding $2^{-48}$ at every prescribed $N\ge39$. At each such fixed period the complete signed integral admits a mass root at sufficiently small positive coupling. All earlier prescribed periods have none in the cap at sufficiently small coupling. For sufficiently large fixed $N$ the root is unique and simple throughout the cap for every convex combination of the electric and magnetic probes. The positive-coupling threshold may depend on $N$. [All-period sign proof](reviews/all_period_negative_endpoint.md) · [Separate sign review](reviews/all_period_endpoints_scope.md) · [Full-cap uniqueness and review](reviews/global_probe_uniqueness_scope.md) · [Finite probe and contact review](reviews/finite_probe_rectangle_scope.md)

Every convex probe has a compact determinant at least $3/8$ of the explicit axial lower bound throughout the mass cap at every prescribed $N\ge9$. [Mixed determinant proof](reviews/mixed_probe_determinant.md) · [Independent review](reviews/mixed_probe_determinant_scope.md)

At the prescribed running stiffness the two independent signed Ward products admit a finite physical transfer-state sum with a controlled error in units of the original current squared. The full-cap gap cutoff is $84\log N$ and the October forest cutoff is $30\log N$. [Finite spectrum and error](finite_physical_spectrum.md) · [Electric-row bound](reviews/running_shifted_rows.md)

Two disjoint cuts give [certified joint Pfaffian integrals and two translated odds roots](physical_period/paired_temporal_fibers.md). On a good spatial exterior, [sparse temporal updates](reviews/sparse_temporal_conditionals.md) admit an exact parallel rejection draw. A [two-cut open inverse](reviews/open_temporal_slab.md) removes $N/3-1$ time slices from the source solve with an absolute signed-product error estimate under the original sea.

For positive densities with pointwise ratio between $a^2$ and $b^2$, $0<a\le b$, the posterior mass of every event changes by at most $(b-a)/(b+a)$ after conditioning on one actual October output of positive reference density. This includes the two anchored conditional laws in the sparse-bond estimate. The theorem compiles against the clean and release October libraries with identical objects. [Lean theorem](OctoberConditionalOdds.lean) · [Build receipt](conditional_odds_receipt.json)

On periods 36, 45, 54 and 72, the 24 spatial-box certificates give a second October lift floor above $1/72$ at every temporal and outgoing field on the stated spatial exteriors. The least bound after the periodic time comparison exceeds $25955/10^6$. [Calculation and archived data](physical_period/neumann_second_lift.md) · [Independent spectral review](reviews/neumann_second_lift.md)

At fixed complete temporal field in the running mass window, the original integrated coarse sources admit a quantitative comparison with their history-dependent Gaussian contacts. The estimate retains fine insertions and applies to both signed Ward products. [Proof](physical_period/temporal_coarse_sources.md) · [Independent source review](reviews/temporal_coarse_contact.md)

Fixing every temporal link and every link entering the complete physical clovers preserves a positive original signed vacuum down to $m=-4803/(10000\beta)$ at large cutoff. The conditional sources satisfy the signed comass and separated-row bounds. A single good spatial set valid for all temporal assignments gives coefficient $103/400$. [Conditional forest proof](physical_period/conditional_angular_forest.md) · [Independent analytic review and exact constants](reviews/conditional_angular_forest.md)

At 48 sweeps, the overlapping spatial boxes with temporal bonds certify the $1/72$ second-lift bound at the running test mass $-12/(25\beta)$ at both starts for periods 36, 45, 54, 72, 90 and 108. The independent angular perturbation bound permits all spatial adjoint links to move simultaneously by operator norm $3/160$ on these twelve fields. The sitewise refinement below treats period 81. [Proof and all fields](reviews/neumann_temporal_tubes.md) · [Exact replay](physical_period/replay_neumann_tubes.py)


At period 81 the spatially resolved comparison certifies the running-mass second lift above $19452721/10^9$ and $24502221/10^9$ at the cold and hot starts. All fourteen sampled fields retain $1/72$ under a simultaneous adjoint spatial perturbation of norm $1/240$. Sixty-six compact Dirichlet trials also bracket the massless fine kinetic eigenvalues from above. [Period-81 proof and replay](reviews/neumann_temporal_tubes.md) · [All fourteen two-sided enclosures](reviews/dirichlet_spectrum.md)

On the original signed law at $-4803/(10000\beta)\le m\le0$, fixing the physical clover slabs, every internal temporal link, and both long-arc products leaves the mean second lift above $I/16$ at sufficiently large cutoff. The same physical fine Ward integrals depend on only eight temporal matrices per spatial line after spatial integration. A different set of pinned transporters leaves one temporal Haar variable on the whole torus and gives a floor above $1/48$. Fixing the entire temporal field gives a cutoff-independent positive floor for fixed October patch order. [Marked-plane estimate](physical_period/marked_temporal_arcs.md) · [Independent proof and exact rotation average](reviews/signed_mean_second_lift.md) · [One-coordinate integral](reviews/single_temporal_coordinate.md) · [Four fundamental assignments](reviews/four_temporal_assignments.md) · [Lean scalar checks](marked_planes_receipt.json)

The original signed Ward numerator still requires an oriented two-history integral on the prescribed interacting family. An exact center flip reverses all point-source clover leaves at fixed temporal field. Even the positive transfer selfcorrelator receives a strictly negative conditional contribution. [Endpoint calculation and score scope](reviews/conditional_endpoint_scope.md)

At $\beta=4\log N$ the 48-sweep fields give certified original Ward rows at $m=\pm12/(25\beta)$. At period 45, hot start and time origin zero, the numerator is negative at the negative test mass and positive at the positive test mass. The determinant is negative at both endpoints. The same-field kinetic lower bound guarantees continuity of the numerator between these masses. The later [mass-curve certificate](physical_period/wide_mass_root.md) keeps the determinant strictly negative at this crossing and locates the zero above the original cap. [Interval worker review](reviews/running_ward_rows.md) · [Four field records](physical_period/ward_running_pilot.xz) · [Signed product replay](physical_period/replay_running_rows.py)

At the original masses $\pm1/2592$, all 248 projected inverse columns are now available on the four eight-sweep fields. At $N=39$, moving all 64 selected temporal links on each of the two exteriors preserves a positive numerator and determinant for effective mixing odds from $1/2$ to $8$. [Complete column archive](physical_period/ward_columns_eight.xz) · [Proof](reviews/multibond_projected_rows_scope.md) · [Spin-resolved interval replay](reviews/check_column_spin_fibers.py)

At the fixed positive mass, the unrestricted odd/even ground-energy difference exceeds the bare rest energy by at least $[1/(4(1+m))+o(1)]/\beta$. The full physical spin-Gram upper bound at $N/3$ gains a factor exponential in $-N/\beta$. Separately, two independent endpoint-slab integrations with their exterior give both Ward products at exponentially small error relative to the squared least physical spin norm. The published October kernel keeps a common frame tag at each coarse site when its bond tags are summed. [Energy estimate](physical_period/positive_endpoint_slice_shift.md) · [Face cuts and coarse observations](physical_period/two_endpoint_slabs.md) · [Both Lean builds](slab_tags_receipt.json)

One mass-independent restricted gauge event gives a unique admissible zero with $N^4m_N\to-4\pi^4$ and both endpoint signs. Its fraction of the full signed vacuum has logarithm $(-108+o(1))N^4\log N$, uniformly in the cap. Deleting this event preserves the unrestricted products to that absolute exponential scale. [Conditional zero](reviews/soft_pulse_mass_cap.md) · [Opposite signs at the same rest-energy rate](reviews/soft_pulse_signs.md) · [Full vacuum weight](physical_period/soft_pulse_weight.md)

At $m=-12/(25\beta)$, the absolute original two-gluino row divided by the full signed vacuum has upper logarithmic rate $-1/10000$ at speed $N/\beta$ and separation $N/3$. The ordered determinant expansion retains its temporal exponent through Pfaffian zeros, including at every even source degree with odd groups at both ends. On the measured hot orbit at period 45 all 45 origins instead give a negative and strictly decreasing fitted quotient over the full broad mass cap. [Signed source decay](physical_period/signed_temporal_decay.md) · [Complete hot mass curve](physical_period/running_hot_orbit_mass.md)

On the oriented period-45 hot tube the first ratio of time-origin likelihoods admitting a zero anywhere on the original cap lies between 10798849/10000000 and 10799014/10000000. The first zero is simple and occurs at the negative endpoint. Both Lean builds reproduce the exact loss in maximum signed response under the October gauge push. [Physical calculation and replay](physical_period/likelihood_support.md) · [Independent review](reviews/likelihood_support_scope.md)

At the unrestricted positive endpoint, all fundamental-cycle folded angles at every October scale admit simultaneous observation at the physical separation. On terminal tori of side at least four the single-step worst-case likelihood has sharp logarithmic rate $-8a$ for angular folding order $\lceil aN/\log N\rceil$. The full physical numerator ordering is open. [Gauge kernel and original Ward rows](physical_period/terminal_cycle_angles.md) · [Independent Haar proof](reviews/terminal_cycle_angles_scope.md)

On the period-36 hot tube at $m=1/2592$, reflection changes the sign of the fitted numerator. The unique reflected-history probability giving a zero lies between $0.30756683$ and $0.31445252$, with a negative fitting determinant. On the unrestricted positive-endpoint law the proved spin weights give positive numerator and determinant at increasing gaps through $\lfloor\beta^{1/2048}\rfloor$. On the signed subpole interval the fitted quotient times the fourth power of the separation tends to $21/2$ on a separate increasing window. The sign at $N/3$ on either unrestricted trajectory remains open. [Period-36 archive and replay](physical_period/hot36_projected_orbit.md) · [Positive-endpoint spin weights](reviews/positive_endpoint_threshold_weights.md) · [Stiffness window](reviews/positive_endpoint_quantitative_window.md) · [Signed subpole coefficient](reviews/subpole_microscopic_residue.md)

For the signed physical source on arbitrary time sheets the temporal exponent contains the smaller sum of alternating gaps on the thermal circle. At the running mass $-12/(25\beta)$ the change in either original two-history Ward product under all-level folded-angle observation has upper rate $-8a-1/5000$ at speed $N/\beta$. [Temporal matching, mass removal and signed normalization](physical_period/temporal_matching.md) · [Independent scope review](reviews/temporal_matching_scope.md)

At $m=-12/(25\beta)$ the physical odd/even ground energy in fine units, multiplied by $\beta$, has lower limit at least $3/10000$. Projection onto even parity on the longer arc changes either Ward product at $N/3$ with upper rate $-3/10000$ at speed $N/\beta$. The bounds retain both real spin structures through Pfaffian zeros. [Proof and unfolded October measurements](physical_period/signed_winding.md) · [Independent winding review](reviews/signed_winding_scope.md) · [Both Lean builds of the observation bound](signed_observation_receipt.json)

At $t/N=1/3$ the compact weak-coupling full-probe root coefficient lies in $(768.94802,768.94804)$. The separately Fourier-transformed source at the lowest fermionic frequency gives a small residual even at fixed positive mass. In the separated unrestricted positive-mass transfer problem the four-time filter gives a necessary reversal of a relative decay rate if either Ward sign fails. [Compact coefficient](reviews/compact_root_aspect.md) · [Fourier observable](reviews/physical_matsubara_spin_gram.md) · [Original separated source](reviews/positive_threshold_transfer_filter.md)

The absolute signed two-gluino coefficient at separation $r$ has upper bound $C_c\exp[-c|r|_{\rm per}/\beta]$ for every $c<4803/10000-b$ at $m\ge-b/\beta$ in the running strip. Resolving the sixteen spin closures replaces the distance by the nearest Euclidean image in the specified winding sector. This also bounds the spatial tails and complex spatial momenta of the original separated rows. [Wilson bond identity and sixteen closures](physical_period/euclidean_winding.md) · [Independent proof](reviews/euclidean_winding_scope.md)
