# The second Wilson–Majorana gap under the October gauge kernel

At bare mass $m=-1/2592$, let $L_2=D_1(U)+Q_2(V)^\dagger Q_2(V)$ be the original second lift. The intermediate field $V$ follows the outgoing October transition at stiffness $z=\beta\,\mathrm{penalty}$. The fixed fine field $U$ in the numerical runs is the seam-holonomy field of [PR 167, equations (2)–(5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4554ba9c48940114ffe0a37a03b298b3ee4cf39b/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md). The two charged colors have periodic effective momenta and the neutral color has antiperiodic temporal momenta.

At fixed fine input the original conditional mean exceeds $I/64$ for every flat holonomy at all four production stiffnesses $3.64,3.66,3.68,3.70$, uniformly throughout the mass cap. On a sufficiently smooth fine field it exceeds $I/66$. For arbitrary fine fields the fractions of low Hermitian modes and low singular modes are each bounded by 101 times a local bad-window fraction. Both singular subspaces, including their fine lifts, decay exponentially away from the bad windows. [Singular-subspace estimate](fixed_input_singular_review.md) Under the pure Wilson, absolute bare Pfaffian, or bounded three-mass fine law the expected low fraction tends to zero at weak coupling uniformly in the periods. [Flat crossover bounds and 216-side measurements](flat_threshold.md#the-cluster-stiffness-interval) · [Fixed-input proof](rough_fixed_input.md) · [Independent scope review](rough_fixed_input_review.md)

With $z=b\beta$ and $-k/\beta\le m\le0$, the full conditional joint inverse has exponential mean-square decay uniformly over sufficiently large admissible periods whenever $kb<64/137781$. This includes the intermediate inverse at fixed fine input before averaging over the pure Wilson, absolute Pfaffian or bounded three-mass fine law. [Negative running mass](running_conditional_inverse.md) · [Independent AI review](running_conditional_inverse_review.md)

For the sampled joint theory at $\beta=4\log N/K$ and $z_1=b\beta$, the first absolute moment of the projected propagator at separation $l$ is bounded by $C(e^{-cl}+e^{-c\beta^3})$ for every fixed $b,k>0$ and $-k/\beta\le m\le0$. At $m=-k/\beta$ the negative logarithm of the probability of a negative eigenvalue of the Hermitian second Schur part lies between $c\beta^3$ and $C\beta^3$. [Sampled source and rare-event proofs](sampled_running_source.md) · [Independent AI review](sampled_running_source_review.md)

Expanding on-site mass pairs on the actual defective rectangles removes the distance-independent term from the sampled propagator and every fixed odd–odd source bound. At physical logarithmic running the result is $C_j e^{-cl}$ on a fixed mass interval containing zero. [Pfaffian path proof](sampled_defect_expansion.md) · [Exact sign replay](check_defect_paths.py) · [Independent AI review](sampled_defect_expansion_review.md)

Every funded October blocking prefix, and the original bare Wilson input, satisfy a signed-normalized separated-source estimate on the strict forest mass interval. For an odd number of fine rows on each side, the product of the original row weights gains $e^{-cr/\beta}$ at terminal-cell distance $r$. The estimate is holomorphic under small complex site-mass perturbations with bounded total absolute strength. At fixed positive fine physical time separation, each unrescaled local clover Ward channel summed over the spatial sink is at most $C\beta^{13}/N$. [Proof](funded_separated_sources.md) · [Independent AI review](funded_separated_source_review.md)

On every fixed-period mesh of the actual October schedule, a plaquette restriction on tiles of shrinking physical width preserves the fine thermal reflection form at all tile interfaces and every real bare mass. After integrating the final fermion it changes the entire fine and intermediate source hierarchy, summed over its exterior coordinates, by at most $e^{-VA_N/83}$ under the hypotheses of the proof. The true and restricted Ward polynomials at each fixed interior time fraction have matching local zero counts, including at the lattice time nearest to one third from below. [Physical source comparison](all_real_tiled_sources.md) · [Funded Ward times](funded_ward_times.md) · [Scope review](all_real_tiled_sources_review.md)

On each fixed-period October refinement, the thermal Wilson Pfaffian at positive mass is bounded on every gauge field by two pure Wilson weights with shifted bare stiffness. At masses $|m|\le M/\beta$, the relative entropy per fine site of the positive law weighted by the norm of the full source tensor tends to zero uniformly in its degree. For the signed Ward insertion the reviewed cancellation estimate holds at almost every fixed mass displacement. [Stiffness comparison and source-order estimate](funded_wilson_pfaffian_sandwich.md) · [Physical Ward insertion](funded_ward_rooted_pressure.md)

At any real mass tending to zero, the joint deviations of the six fundamental plaquette energies under each positive complementary-source law have the October pure-gauge rate. For the total scaled energy at $x>0$ the rate is $x-9/2-(9/2)\log(2x/9)$, at every source degree. [Derivation and independent AI review](funded_source_curvature_rate.md)

For the three signed Ward polynomials one can impose the local Maxwell curvature law in every translated cube of shrinking physical width. At almost every fixed pole-scale mass displacement the relative error is exponentially small in the cube volume, keeping the signs of the numerator and fitting determinant. A tiled version preserves thermal reflection positivity at all tile interfaces. [Local restriction and proof](funded_ward_cube_rate.md) · [Independent AI review](funded_ward_cube_rate_review.md)

### Operator averaged before diagonalization

On the $144^4\to48^4\to16^4$ torus, the one-link adjoint mean is the ratio $I_3(z)/I_1(z)$ of modified Bessel functions, continued by zero at the origin. A pair of shortest paths contributes this ratio to the power of the number of links belonging to exactly one path. This integrates the gauge law exactly. Numerical diagonalization uses both sets of 81 aliases, 495 charged and 1,320 neutral momentum representatives. The smallest Hermitian eigenvalues below are rounded to nine decimal places. The largest retained eigenpair residual was below $5\,10^{-15}$. [Path integral and cell certificate](conditional_coarse_gap_review.md) · [Full numerical record](b08-flat144.json)

| $z$ | Minimum eigenvalue of the conditional Hermitian mean |
|---:|---:|
| 0 | 0.002948919 |
| 1 | 0.003618425 |
| 4 | 0.020493156 |
| 16 | 0.290767835 |
| 64 | 0.505436854 |

For every $z\ge4$ and flat fine holonomy, an exact Bloch estimate proves that the gap exceeds $1/72$ throughout the mass cap. For $0\le z\le3$ the charged constant on the PR thermal background gives an upper bound below $1/72$. [Proof at all momenta](flat_threshold.md) · [Rational certificate](certify_bloch_gap.py)

At Haar noise the charged constant has exact Rayleigh quotient $1/243-3/2591<1/72$. For every stiffness and flat fine connection the exact certificate gives a lower bound $173/2052000$ throughout the original mass cap. At Haar noise arbitrary fine fields satisfy the lower bound $47/263520$. For arbitrary fine fields at positive stiffness the [nearest-neighbor shell estimate](haar_minorization_review.md) gives a sufficient negative mass width with inverse-stiffness coefficient $64/137781$.

For the original Wilson-distributed fine field, all sufficiently large Wilson inverse couplings at fixed patch give the volume-independent bound $173/8208000$ on the mean Hermitian part throughout the same mass cap, uniformly in outgoing noise stiffness. The proof bounds the actual predictors on small-curvature patches and localizes the first lifted inverse on the complementary cells. [Wilson-law estimate](wilson_mean_gap.md)

Along $z=b\beta$ with fixed $b>0$, the weak-coupling lower limit of the smallest eigenvalue of the mean is at least $643/21600>1/72$. This holds under the pure Wilson law, the absolute bare Majorana Pfaffian, and the absolute joint two-block Pfaffian with the final gauge field integrated. A relative-entropy estimate controls both fine plaquettes and tagged outgoing-link errors. [Absolute Majorana-weighted mean](absolute_joint_mean.md)

For the Wilson law with both October kernels and the absolute joint Majorana weight, one can hold the final gauge field fixed and integrate the intermediate and fine fields. Residual gauge symmetry and a deterministic estimate on the embedded final sites give $\mathbb E[\operatorname{Re}L_2\mid V_2]\ge(139/864)I$ at every stiffness throughout the mass cap. For the signed mean a negative-weight fraction below $127/3571$ suffices to retain a gap above $1/72$. [Proof](gauge_orbit_mean.md) · [Independent AI scope review](gauge_orbit_review.md)

### Operator diagonalized separately on each draw

On $36^4\to12^4\to4^4$, each draw samples all 216 internal links per second cell and averages the ordered adjoint transports along every shortest path. The matrix-free eigensolver targets the smallest Hermitian eigenvalue. The last column is a residual norm. The following decimals summarize the 12 observations per row.

| $z$ | Seed | Minimum | Mean | Maximum | Largest residual |
|---:|---:|---:|---:|---:|---:|
| [0](b08-sample36-z0.json) | 1670 | 0.001999206 | 0.002179719 | 0.002328708 | $5.78\,10^{-12}$ |
| [4](b08-sample36-z4.json) | 1671 | 0.015866460 | 0.016603150 | 0.017491968 | $5.18\,10^{-11}$ |
| [16](b08-sample36-z16.json) | 1672 | 0.240962270 | 0.244870782 | 0.249239365 | $2.03\,10^{-9}$ |

On Beijing A8, the same seed 1671 at $z=4$ gave the following two-pass Lanczos observations. Each residual was computed by applying the original operator to the reconstructed unit vector. The three draws use the same seed at different volumes. They supply one observation per volume. [Cluster receipts](b08-a8-replays.json)

| Fine side | Intermediate side | Final side | Lowest Ritz value | Direct residual |
|---:|---:|---:|---:|---:|
| 36 | 12 | 4 | 0.017422129246308645 | $3.49\,10^{-10}$ |
| 72 | 24 | 8 | 0.017087267665668367 | $1.18\,10^{-9}$ |
| 144 | 48 | 16 | 0.016980392534580533 | $1.33\,10^{-9}$ |

The independent NumPy conditional-mean replay on the $144^4$ fine torus covered all 495 charged and 1,320 neutral representatives at each of the five stiffnesses. The five minima agreed with the SciPy record to within $2.45\,10^{-15}$, including the recorded minimizing momenta. Both job checkpoints passed their CRC32 checks. [Mean replay](replay_mean_numpy.py) · [Sampled replay](numpy_lanczos.py)

On the $72^4$ fine lattice, 20 independent draws per stiffness gave counts of lowest Ritz values below $1/72$ as follows. Every retained residual is below $2.44\,10^{-9}$. A subthreshold Rayleigh quotient supplies an upper bound on the true minimum. A Ritz value above threshold alone gives no lower spectral enclosure. [All 120 seeds and residuals](b08-a8-crossover72.json)

| $z$ | 3.45 | 3.55 | 3.65 | 3.75 | 3.85 | 4.00 |
|---|---:|---:|---:|---:|---:|---:|
| Subthreshold Ritz values out of 20 | 20 | 20 | 18 | 0 | 0 | 0 |

On the $144^4$ fine lattice, all 48 prespecified pilot seeds were recovered. Eight independent draws per column gave the following counts. The largest direct residual was below $2.50\,10^{-9}$. [Both original streams, all seeds and checksums](b08-a8-crossover144.json)

| $z$ | 3.45 | 3.55 | 3.65 | 3.75 | 3.85 | 4.00 |
|---|---:|---:|---:|---:|---:|---:|
| Subthreshold Ritz values out of 8 | 8 | 8 | 8 | 0 | 0 | 0 |

A second $144^4$ run produced 625 complete records before its allocations ended simultaneously. Counts include every complete record. The amount completed on each rank depends on runtime. [Original CRC-checked records](b08-a8-crossover144-first.rows.gz)

| $z$ | 3.60 | 3.62 | 3.64 | 3.66 | 3.68 | 3.70 | 3.72 | 3.74 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Subthreshold / recorded | 86/86 | 75/75 | 82/82 | 36/77 | 0/78 | 0/78 | 0/76 | 0/73 |

At each fixed finite stiffness and $-1/2592\le m<0$, the local periodic witnesses give
$$
\lambda_{\min}(\operatorname{Re}L_2)\longrightarrow\frac{3m}{1+m},
\qquad s_{\min}(L_2)\longrightarrow0
$$
in probability as the torus grows. The second quantity is the least singular value. Separate local witnesses realize the two limits. Both extend to actual Wilson-distributed fine links. With both October kernels and the absolute joint Pfaffian, the same limits hold uniformly in the fixed final gauge field for fixed patches and stiffnesses satisfying the source branch hypotheses. The interacting signed Ward condition at logarithmic running remains open. [Flat fine field](rare_box_review.md) · [Wilson fine fields](wilson_rare_support_review.md) · [Full absolute joint density](joint_pfaffian_boxes.md)

The original signed two-projection Ward estimator has a separate four-chain finite-volume pilot at $N=6$ and $t=2$. [Source conventions, sign checks and raw measurements](../ward_ensemble/README.md)

### Exact elimination at fixed gauge fields

Deleting the embedded final centers leaves 80 of every 81 intermediate sites. For every pair of compact gauge fields on the admitted tori, the Hermitian part of the second lift compressed to those sites exceeds $I/4608$ throughout the mass cap. The eliminated inverses are exponentially local and have positive oriented Pfaffian factors. The remaining twelve-component-per-final-site Schur matrix carries the complete joint sign and all possible zeros. [Proof](anchor_complement.md) · [6,561-site integer certificate](certify_anchor_complement.py) · [Independent AI scope review](anchor_complement_review.md)

At a sampled pair of fields and an admissible October tag, all zeros and the oriented joint sign reduce further to twelve coordinates per bad nine-cell. The number of singular values at or below $1/4608$ is at most twelve per bad cell. At $1/72$ the count is at most 972 per bad cell, and the entire low singular subspace decays exponentially in distance from their union with volume-independent constants. The absolute joint law gives a vanishing expected local spectral weight at weak coupling. [Counts, sign and local traces](rare_centers.md) · [Spatial estimate](rare_localization.md)

A bad cell that shares a face with a good cell can also be eliminated. The full sign and all possible zeros reduce to twelve coordinates per bad cell whose eight face-neighbors are all bad. The complete singular subspaces below $1/4608$ decay exponentially away from these cells. [Local estimate and explicit constants](deep_bad_cells.md) · [Independent AI scope review](deep_bad_review.md)

On the event that all fine enclosing patches satisfy the curvature test, the negative joint sign requires nine disjoint intermediate bond errors. A one-link polynomial Haar bound controls their joint probability. It gives a normalized signed Hermitian mean above $I/72$ in the stated volume and noise-stiffness regime, including the fixed-final-field version. [Conditional signed theorem](noise_clusters.md) · [Independent AI scope review](noise_cluster_review.md)

At $\beta=4\log N/K$, $z_1=b\beta$ and every vanishing bare mass, the unconditional negative joint-sign probability is bounded by $C_dN^{-d}$ for every fixed $d>0$ with the final link field integrated. The signed mean exceeds $I/72$. The original two-block complementary source tensors have uniform comass bounds at every degree, and the absolute first inverse moment is bounded uniformly in the cutoff. [Logarithmic-coupling proof and independent reviews](logarithmic_joint_sign.md) · [Source and inverse bounds](logarithmic_joint_sources.md)

At sufficiently large fixed inverse coupling, the expected fraction of low singular values has a stretched-exponential bound in the inverse threshold. At zero mass any limiting expected density has finite inverse moments of every fixed order. The finite-torus bound includes the side-length cutoff. [Density estimate](logarithmic_joint_tail.md) · [Independent AI scope review](joint_spectral_tail_review.md)

### Replay

The local pilots used Python with NumPy 2.2.6 and SciPy 1.16.1. The exact cell certificate uses SymPy 1.14.0. The high-precision null-mode check uses mpmath 1.3.0. Each invocation below writes to a new output path or prints a check result.

```sh
export VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B certify_flat_cell.py
python3 -B certify_bloch_gap.py
python3 -B verify_rare_box.py
python3 -B check_sampling.py
python3 -B flat_gap.py --final-side 16 --output mean-144-replay.json
python3 -B sample_gap.py --final-side 4 --coupling 0 --samples 12 --seed 1670 --output sample-z0-replay.json
python3 -B sample_gap.py --final-side 4 --coupling 4 --samples 12 --seed 1671 --output sample-z4-replay.json
python3 -B sample_gap.py --final-side 4 --coupling 16 --samples 12 --seed 1672 --output sample-z16-replay.json
```

### Massless inverse moments and prescribed final connections

At zero bare mass every fixed inverse moment of the second Schur operator norm is bounded at logarithmic Wilson running, uniformly under the absolute joint body and each nonzero complementary-source comass law. At fixed sufficiently large stiffness the normalized spectral measures converge in every inverse moment along weakly converging subsequences. [Microscopic plaquette estimate and volume limit](massless_joint_inverse_moments.md) · [Independent AI review](zero_mass_inverse_second_review.md)

At logarithmic running the massless joint inverse decays exponentially in expectation between arbitrary deterministically prescribed separated sets. At fixed sufficiently large stiffness the corresponding estimate holds between individual nine-cells under the translation-invariant integrated law. [Distance estimate](massless_joint_exponential_decay.md)

The logarithmic sign, source and massless inverse estimates also hold at a prescribed final gauge field for sufficiently small second stiffness relative to the Wilson stiffness. For flat final connections, any fixed upper bound on that ratio suffices. For final fundamental plaquette chord tending uniformly to zero, the physical-running conclusions still hold. [Conditional estimate](prescribed_terminal_joint_gap.md) · [Independent AI review](prescribed_terminal_joint_review.md)

### Signed clamped histories on the recovered October calendar

At the original pure-gauge bare couplings and fixed physical period, every nonempty prefix of actual funded steps admits a signed fermion extension with bare mass $m\ge-c_0(1+\beta)^{-1-\epsilon}$ for every fixed $0<\epsilon\le1$. Its negative clamped fraction is at most $\exp[-c_\epsilon\beta^{2+2\epsilon}\log(2+\beta)]$. A total ratio satisfying $L^4\ge C\log(2+\beta)$, or the first odd step alone, admits the larger inverse-coupling mass window. The final gauge field is integrated and its fermion is zero. [Funded factors, physical normalization and signed estimate](funded_october_clamped_sources.md) · [First-step degree proof](first_funded_odd_ratio_sign.md)

The complementary-source bounds extend to the complete set of fine and intermediate sources on these histories. They give a zero-free trace-norm disk for the connected generating function of fermion bilinears, of fixed radius on the stated later layers. Across a growing ultraviolet interval the signed coefficients factor into the original one-step fermion contacts with an explicit error, including bounded gauge insertions. Identification of the critical Ward mass and its noncontact correlations remains open. [Joint sources and logarithm](october_retained_history_sources.md) · [Funded ultraviolet interval](funded_uv_contact_factorization.md) · [Scope review](october_retained_history_review.md)

### The explicit mass interval at every funded prefix

Let $x_*>2$ solve $\log(x_*/2)=1-1/x_*$. For every fixed $b_0<2/x_*$ with $b_0\ge0$, all nonempty funded prefixes now admit $m\ge-b_0/\beta$ with negative-Pfaffian probability at most $Ce^{-c\beta^2}$. Each unit fine row on $s$ sites costs at most $C_{b_0}\min(\sqrt\beta,s^{1/4})$. This also gives a cutoff-independent disk for local mass insertions with bounded sum of absolute coefficients. Under the published necessary condition for nontrivial supercharges, the physical trajectory must reach or pass this endpoint. [Terminal-cell estimate](funded_cell_source_bound.md) · [Forced-box extension and scope](funded_forest_mass_window.md)

The correlated angular integral improves the necessary coefficient for a negative physical mass trajectory supporting all four real supercharges and nonzero translations. If $x>2$ solves $\log x-(\log56)/6=1-1/x$, then $\liminf(-m_N/g_N^2)\ge1/(2x)>19/160$. All funded prefixes have the signed estimate on each strict interval $-\beta m\le b_0<2/x$. The finite spectral log inequality and the negative scalar exponent at $-\beta m=19/40$ compiled against both October libraries. [Correlated forest proof and reviews](correlated_forest_mass.md)

The $144^4$ sample now has the first 32 planned seeds of each of the 16 original shards. This fixes 64 draws at each stiffness by seed, independently of which ranks finish fastest. In increasing order $z=3.60,3.62,3.64,3.66,3.68,3.70,3.72,3.74$ the counts of Ritz values below $1/72$ are $64,64,64,31,0,0,0,0$. All 512 direct residuals are below $2.50\times10^{-9}$. These are separate draws with the fine connection held fixed in the original seam frame. A Rayleigh value above threshold by itself gives no lower bound on the smallest eigenvalue. [512 ordered records](b08-a8-crossover144-first32-per-shard.rows.gz)

### Spectral density at finite stiffness

For the two sampled ratio-three steps at zero bare mass and fixed finite stiffness, the negative logarithm of the limiting expected fraction of Hermitian eigenvalues or singular values below $u$ lies between positive constant multiples of $u^{-2}\log(1/u)$ for sufficiently small $u$. The lower count for the singular values uses a compact charged fine Wilson trial and independent intermediate link phases. Its exact squared fine residual coefficient is $53144/55$. The Hermitian edge at negative mass is $3m/(1+m)$; the singular-value extension there concerns the operator shifted by this edge. [Hermitian count](massless_hermitian_lifshitz_exponent.md) · [Singular count](massless_singular_lifshitz_exponent.md) · [Shifted edge](negative_mass_hermitian_lifshitz_edge.md) · [Five finite stencil replays](compact_trial_replay.rows) · [Replay script](check_compact_wilson_trial.py)

For the funded mass interval with $b_0<2/x$ in the correlated forest theorem, one can prescribe any forest of terminal links with no loss of gauge-invariant source comass or vacuum normalization relative to their fully integrated values. With $r$ extra edges and outgoing stiffness $z$, the auxiliary relative error increases by at most $e^{2zr}$. For long paths the exact $SU(2)$ noise convolution can give a smaller cost. [Conditional source proof](terminal_cycle_sources.md) · [Independent AI scope review](conditional_terminal_cycle_review.md)

At fixed physical period the conditional internal Wilson curvature bound permits a flat-lattice upper bound on the angular entropy. The return counts through ten steps give a strict necessary bare mass coefficient $3/25$ under the stated supercharge and nonzero-translation hypotheses. [Physical mass estimate and AI reviews](flat_plaquette_forest_mass.md) · [Parity determinant bound](dyadic_forest.md)

The [all-mass weighted curvature estimate](all_mass_source_spectra.md) controls local Wilson spectra under the absolute physical source laws. At time $N/3$ restricting to fields with small plaquette price isolates the same signed Ward zeros with multiplicities in exponentially narrow mass sets. The existence of a real critical root with nonvanishing Ward denominator remains open. [Root comparison](physical_ward_plaquette_zeros.md) · [Independent AI scope review](all_mass_ward_weyl_review.md) · [Matched cluster gap measurements](flat_threshold.md)

For fixed original site tags, both the bond-predictor choices and the independent October noises can be integrated exactly on the full 81-site cell using the first two adjoint moments of each oriented bond. Its conditional Gram is uniformly positive at every fine field and has a lower bound of order $z^{-2}$ at large outgoing stiffness $z$. [Triangular covariance identity and evaluator](cell_innovations.md) · [Independent exact check](cell_innovations_review.md)

For $z\ge91/25$ all fine fields with central plaquettes give an averaged second lift above $33I/2048$, including noncommuting fundamental cycle lifts. The volume-independent neighborhood in the folded plaquette chord gives a gap above $I/64$ throughout the test mass cap. At stiffness $\beta=4\log N$ the expected fraction of conditional eigenvalues at or below $1/64$ tends to zero. The probability that every plaquette satisfies the sufficient small-chord test also tends to zero. [Fixed-field proof](projective_flat.md) · [Source cutoff and Bloch review](projective_flat_review.md) · [Original signed sampling and exceptional-field estimates](projective_gap_probability_review.md)

The full original synchronization radius already includes its closed frame boundary. For a nearest-point tube of radius $r$ in defining dimension $d$, the centroid variance identity gives predictor uniqueness for every trial cost below $r^2/d$, including equality at the source's exhibited cost $r^2/(2d)$. Indeed $2d$ times the trial cost equals the squared distance of the centroid to the trial plus the mean squared distance to the sample points. If all group points were at distance at least $r$, these two terms would sum to at least $2r^2$. [Physical cutoff scope](local_stabilizer_gap_review.md) · [Lean derivation](../../october/OctoberClosedCutoffs.lean)

The comparison on a single final cell uses a $243\times243$ real Schur complement after eliminating the fine spinor. The reflected flat Neumann form exceeds $33I/2048$, and its bad-cell count also bounds the number of low singular values in the conditional mean. [Single-cell calculation](neumann_gap_patch.md) · [Independent review](neumann_gap_patch_review.md)

On the saved period-36 field the exact October mean in one Neumann nine-cell lies strictly between 443559 and 459644 millionths at the negative test mass. All 20,736 four-dimensional Neumann three-cells pass a separate lower-bound test up to both running mass endpoints. Their adjoint-link neighborhoods can be spliced independently. [Whole-field certificate and replay](hot36_whole_field.md) · [Integer and running-mass review](hot36_column_review.md)

At running negative mass the signed clamped scalar is positive at every prescribed full outgoing gauge configuration when the blocking length is at least a sufficiently large constant times the fourth root of the fine Wilson stiffness. The terminal Hessian and distinct-site row bounds hold in these conditional laws. [Derivation](observed_terminal_precision.md) · [Terminal coefficient review](observed_terminal_precision_review.md) · [Local forest review](observed_terminal_forest_review.md)

At the positive bare endpoint the original unrestricted Ward numerator and determinant have the required positive sign for every diverging time lag bounded by a fixed power of the stiffness with exponent below $1/48$. At $t=N/3$ the retained transfer-energy interval has half-width $48/\lfloor\beta^p\rfloor$ for $0<p<1/72$. The sign inside this interval is open. [Positive-mass curl entropy](positive_mass_curl_entropy.md) · [Sorted-path estimate](positive_mass_ribbon_window.md)

On the measured $36^4$ field the ordered two-history numerator changes sign when the translation and reflection restrictions are exchanged. The signs persist at every prescribed value of 288 continuous October loop holonomies. [Signed comparison and replay](hot36_observed_orbit.md)

The observed physical rows obey the one-loop mass-displacement bound after prescribing output cycles, with all-depth estimates for the complete temporal output. Their mass, coupling and outgoing-link derivatives are controlled in the original signed vacuum units. [Two-lift comparison](observed_subpole_moments.md) · [Temporal holonomies](observed_temporal_holonomies.md) · [Observed short-gap signs](observed_temporal_ward_signs.md) · [Mass](observed_ward_mass_derivatives.md) · [Coupling](observed_ward_response.md) · [Gauge rotations](observed_link_fisher.md)

At the physical separation $t=N/3$, a spatial two-clover test at the long-arc midpoint has its Maxwell value with error at most $C_m\beta^{-1/24}(\log\beta)^C$ in each original reflected current norm at $m=1/2592$. The six plaquette prices can also be constrained on thin sets in both histories of the signed fit. [Midpoint proof and review](positive_mass_midpoint_curvature_review.md) · [Arbitrary masks](positive_mass_plaquette_masks.md) · [All-depth October observations](observed_physical_plaquette_masks.md) · [Exact complete-plane price exponent](full_plane_small_price.md)

The published October gauge kernel transports a central winding through every selected level. Lean proves the twisted density, winding-path transformation and cancellation of odd marks. On the physical short-gap Ward tests the cancellation lowers the required length of prescribed temporal cycles. [Lean proof](../../october/OctoberWindingTwist.lean) · [Signed temporal calculation](observed_temporal_center_twist.md) · [Source check](observed_temporal_center_review.md)

At every real bare mass the equal-site six-plane Gram has a least-eigenvalue tail bounded by a constant times a power of its threshold. The inverse moments extend to orders below $k-5$ from $k$ separated sites, including in the absolute original fitting polynomial. The time-folded fields can meet the plaquette restrictions while their electric rows vanish. [Folded fields](reflected_time_price_obstruction.md) · [One-link estimate](signed_six_clover_sheet.md) · [Inverse moments and sign parts](six_clover_inverse_moments_review.md)

At $t=N/3$ the full magnetic divergence has a squared moment of order $\beta^{-2}$ in the normalized current at the reflection midpoint, and its transverse curl has a strictly positive $\beta^{-1}$ coefficient. Spatial clover tests retain a controlled Maxwell comparison on displaced cuts. [Magnetic calculation and exact coefficient bounds](positive_mass_magnetic_divergence_review.md) · [Displaced cuts](positive_mass_shifted_curvature_review.md)

Prescribing powered temporal holonomy traces on every outgoing cycle has an explicit uniform error in physical least-Gram units. The leading surviving character has dimension $h-1$ at generic observed values of the $h$th power. [Wilson sign comparison](observed_powered_temporal_cycles.md) · [Independent Fourier and endpoint checks](observed_powered_temporal_cycles_review.md)

In the original Wilson measure at every real mass, the spatially summed projected Ward traces bound the absolute first moment of the undivided gluino cofactor at each prescribed sink. The mass trace costs at most a factor of $(1+\beta)^{77}$, and the electric part of the centered derivative at most $(1+\beta)^{82}$. These include the physical cut $t=N/3$. [Point and spatially summed estimates](spatial_sum_point_propagator.md) · [Physical square and source review](spatial_sum_point_propagator_review.md) · [The magnetic current direction](magnetic_centered_all_directions.md)

Prescribing every adjoint temporal link on the last October lattice gives an additional exponential decay rate for the absolute error of both normalized, signed fits at the prescribed separation. The rate improves when every adjoint cycle has trace zero. [Original marked integrations](observed_adjoint_temporal_links.md) · [Two running masses and sharp single-cycle rates](observed_adjoint_temporal_links_review.md) · [Lean check of the powered-loop projection](../../october/october_powered_cycle_replay.json)

At the prescribed time $N/3$ and mass $1/2592$, both sign parts of the original numerator and determinant have exact vacuum-normalized logarithmic rate $-2\log(2593/2592)/3$ at speed $N$. The positive and negative masses enter the integrated fit with opposite signs. The numerator lower bound is in units of the actual magnetic selfcorrelation squared; each covariance eigenvalue for the pair of independent-history estimators has twice the sign-mass rate. Both rates persist through all October depths with every outgoing temporal link and any spatial forest prescribed. [Numerator and local inverse](physical_numerator_magnetic_lower_bound.md) · [Determinant and signed coefficient](physical_determinant_face_margin.md) · [Full covariance](fixed_time_ward_covariance.md) · [October observations](observed_physical_fit_masses.md)

At the same cut, the electric diagonal in positive temporal spin and the magnetic diagonal in negative temporal spin have physical upper bound $C_m g^2 e^{-Mt}/N$ for $M=\log(2593/2592)$. Their exponentially weighted time sums through any fixed fraction below half-period are uniformly bounded in $g^2$ units. [Signed spin bound](positive_mass_temporal_spin_bound.md) · [Physical reflection and seam review](positive_mass_signed_polarization_review.md)

On every fine gauge field the original averaged second Wilson–Majorana block has Hermitian gap at least $1/3200$ for outgoing stiffness up to $91/25$ throughout $-1/2592\le m\le0$. Separate shell constants give $1/3650$, $1/6000$ and $1/80000$ through stiffnesses $37/10$, $4$ and $89/20$, respectively. [Five-shell proof and rational certificate](full_cap_noise_gap.md) · [Independent gap calculation and predictor comparison](fallback_predictor_review.md)

The integrated numerator and determinant at $N/3$ can be enclosed using original short-lag spin matrices and an upper bound at the reflected lag $N-3$. At fixed logarithmic running, degree $\lceil N/\beta^{1/3}\rceil$ gives an upper logarithmic error rate $-8/3$ at speed $N/\beta^{2/3}$, uniformly on the full mass cap. Determining either physical sign requires measured or proved bounds on those integrated moments. [Thermal reconstruction](physical_cut_short_moments.md) · [Full-cap derivation and rescaling](full_cap_short_moment_review.md) · [Spin comparisons with identical shorter lags](short_lag_signed_margins.md)

For transverse translates of a $w\times j$ rectangle on the all-antiperiodic torus, the original signed expectation of the product of normalized $SU(2)$ characters is at least the product of $(I_d(\beta)/I_1(\beta))^{wj}$ over their representation dimensions. At $m=-12/(25\beta)$ on the even mesobox refinements this controls adjoint rectangular detours of undivided source rows. At $t=N/3$, inserting a width-one two-slab strip gives a relative lower bound on the full physical clover Gram in each temporal spin. At the fixed positive endpoint both signed fits are positive through diverging lags $u\le c_m\beta^{1/40}(\log\beta)^{-1/4}$. [Character calculation and independent AI review](character_rectangles.md) · [Midpoint current inequality](current_static_strip.md) · [Positive Ward window](positive_mass_static_ribbon.md)

### Gluinos, plaquettes and force in the original separated Ward current

At separation $N/3$, the complete current at either stated mass endpoint has the pure local free canonical gluino state on its central spatial and kinetic cuts. At the kinetic cut it factorizes from bounded continuous tests of finitely many scaled electric representation dimensions. This identifies the first mass-dependent term in the force density. [Slice proof and review](current_slice_gluino_review.md) · [Joint kinetic law](current_kinetic_gluino.md) · [Independent review](kinetic_gluino_factorization_review.md)

At $K=1$ the unsmoothed temporal force divided by $\sqrt\beta$ has Gaussian density with covariance $6I$ up to an integrated error of order $1/\beta$. The first correction reduces the error to $O(\beta^{-2})$. The fourth directional cumulant is $-18/\beta+O(\beta^{-2})$. The original force law also survives prescription of all powered temporal cycle traces at the indicated October resolutions. [Force calculation](physical_cut_temporal_force.md) · [Fourier tail](physical_force_fourier_tail.md) · [Cumulants and density](current_force_cumulants.md) · [October observations](observed_current_force.md)

The two signed current columns at the physical cut give explicit cutoff tails for local electric dimensions, joint temporal price moments, and shared-color electric and magnetic contractions. The leading contraction with one incident temporal face cancels after summing the four leaves of the centered spatial clover. [Dimension cutoff](current_electric_dimensions.md) · [Integer cut](current_fourier_tail_review.md) · [Electric Casimir](positive_current_electric_casimir.md) · [Price transform](current_temporal_price_moments.md) · [Two temporal colors](current_temporal_color_pair.md) · [Incident electric and magnetic faces](current_incident_electric_magnetic.md)

### Bare and joint signs at prescribed terminal holonomies

At $m=-12/(25\beta)$ the negative-orientation bounds are $Ce^{-c\beta^2}$ for the original bare Pfaffian at $z_2\le\epsilon n\sqrt\beta$ and $e^{-c\beta^3}$ for the joint fine/intermediate Pfaffian at $z_2\le C\beta n$. Both are uniform in every rooted temporal product. The bare signed Ward numerator and determinant at $N/3$ retain the upper logarithmic rates $-29/150$ and $-5/6$ at the negative and positive running masses, respectively. The sign of the fitted numerator at the physical separation remains open. [Bare Pfaffian and two-source proof](observed_bare_angular.md) · [Distinct review](observed_bare_angular_review.md) · [Joint spectrum](running_observed_spectrum.md) · [Distinct review](running_observed_spectrum_review.md)

At arbitrary finite second stiffness the predicted temporal products jointly dominate a product-Haar component with weight $e^{-C(1+z_1)n^3}$. At fixed positive bare mass, overlapping Dirichlet Pfaffians give a fieldwise approximation to the full sea; the logarithmic hopping coefficients agree through order $2d+3$ for overlap depth $d$. [Temporal products](dense_cycle_seam.md) · [Dirichlet factors](box_pfaffian_product.md)

### Physical source rows after fermion blocking

At fixed $m=1/2592$, both Ward products at $N/3$ can be computed from the terminal gluino after exactly two blocks with Wronskian-relative error of upper logarithmic rate $-[\log(45/44)-\log(2593/2592)]/3$ per $N$. At $m=12/(25\beta)$ the reduction holds at every fixed admissible depth. At $m=-12/(25\beta)$ a center of 12 extra components suffices in each completely bad rectangle, with a choice of fixed rectangle size giving probability at most $N^{-D}$ that either physical absolute mark needs any extra site, for each prescribed $D>0$. All signs and complementary coefficients are retained on the exceptional histories. [Positive terminal reduction](terminal_only_ward.md) · [Distinct scope review](terminal_only_ward_review.md) · [Negative endpoint and marked probability](retained_bad_cells_ward.md) · [Distinct scope review](retained_bad_cells_ward_review.md) · [First block](first_coarse_ward.md) · [Dirichlet source boxes](first_coarse_endpoint_boxes.md)

At the physical cut the spin matrices at two consecutive short gaps give a positive lower certificate for the Wronskian. They determine a sublinear degree and finite input tolerances for the signed fit at both running masses and the massive endpoint. [Proof and finite interval](ward_wronskian_short_gaps.md) · [Independent review](ward_wronskian_short_gaps_review.md)

At gaps 3 through $3+d$, both original temporal spins give two-sided polynomial bounds on the complete fit at $N/3$. Reflection supplies the high powers from the opposite spin. On the eight periods $N=51,54,\ldots,72$, independent relative errors $2^{-32}$ on the short compact-reference squares still give strict opposite endpoint numerator signs and positive determinants. The logarithmically running physical squares must enter these intervals to apply this finite certificate there. [Reflected bounds](ward_reflected_moment_bounds.md) · [Sixteen endpoint certificates](reflected_compact_endpoint_certificate.md) · [Independent review](ward_reflected_moment_bounds_review.md)

The same short-gap tolerance throughout the mass cap gives a positive determinant and an admissible interior Ward zero on each of these eight periods. On the actual positive-mass running tail the full projected square divided by its compact-reference prediction tends to zero already at gaps $\lceil A\beta\log\beta\rceil$ for $A>16(1+m)$. [Full-cap calculation and running-tail bound](reflected_mass_cap.md)

At the positive mass the running energy correction holds at every lag $3\le u=o(N\ell/\beta)$, $\ell=\lfloor\beta^p\rfloor$, $0<p<1/66$. The compact-to-physical doubling comparison already fails at $u=\lceil\beta\log\log\beta\rceil$. At 24 finite compact endpoints the signed fitted mass exceeds $10^{-5}$ in its expected direction, with certified input tolerances. The two physical Ward products also admit an earlier-time reconstruction with explicit input precision. [Neighboring energy shifts](ward_neighbor_shift.md) · [Finite mass certificates](ward_polarization_projection.md) · [Earlier-time reconstruction](ward_earlier_time_slabs.md)

At $m=1/2592$ a nonpositive physical numerator or determinant requires at least one of the two central suppressed plane fractions to approach or exceed $1/4$ along that subsequence. This follows from concentration of the signed transfer frequency in the positive unrestricted spin measure at $t=N/3$. For running masses, the [compact decay comparison](running_compact_spin_decay.md) controls the compulsory change in energy, and a [finite sign test](running_endpoint_spin_test.md) permits independent energy shifts in the two spin projections. [Central fraction and archive obstruction](central_plane_ward_spectrum.md) · [Independent review](central_plane_ward_spectrum_review.md)

The [four central diagonal readings](central_diagonal_sign.md) bound the positive fixed-mass fitted quotient under their stated physical margins. In the [folded cap-mass pilots](folded_plane_pilots.md) every positive cold/hot mixture fails the ten-reading certificate at all three periods.

On the six origin-zero pilot fields at periods 36, 45 and 48 a common negative spin projection persists throughout the closed mass cap. The rows include four interior masses per field, with the resolvent remainder enclosed between nodes. [Mass interpolation and cluster archives](pilot_spin_mass_cap.md) · [Independent review](pilot_spin_mass_cap_review.md)

For the integrated positive running mass $m=h/\beta$, subtracting the Poisson time kernel cancels all reverse lags. The resulting forward sum bounds the low-energy weight and the centered derivative at $t=N/3$ for the electric plus-spin and magnetic minus-spin diagonals. [Running-mass estimate](physical_wrong_spin_window.md) · [Independent review](physical_wrong_spin_window_review.md)

At the negative running mass, intervals of width at most $\eta/N$ in the two temporal spins give both signs of the filtered original Ward quotient at $t=N/3$, each with positive determinant. A symmetric low-energy cutoff at a fixed gap instead gives the exact coefficient $7/11440$. [Signed products and physical intervals](two_history_frequency_sign.md) · [Physical-time review](physical_frequency_boxes_review.md)

The period-48 adjoint reversal reconstructs every central lag from 33 time origins. Throughout a common cold/hot mixture the averaged numerator at the lower mass exceeds the numerator at the upper mass. [Complete time averages and interval archive](adjoint_time_orbit.md) · [Independent replay](adjoint_time_orbit_review.md)
