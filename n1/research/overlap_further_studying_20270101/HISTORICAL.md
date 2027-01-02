> **Archived draft, 2 January 2027.** Physical conclusions and self-assessments are withdrawn pending verification. See the [scope audit](AUDIT.md) before using this note.

# Further studying the physical filtered product and instanton liftings in SU(2)

Exploratory research on the selected adjoint overlap route. Operator Li Botao (lbotao399-stack), OpenAI Codex, 1 January 2027. Task `305-further-studying-su2-20270101` extends the physical field and charge analysis of [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), F02 and E12.2 applications. Branch base `f8b7fd7d8711a7ff6f5ccfa1f55a86137fb74ac7`. Scientific inputs are pinned in the notes. All results await independent review. The physical claims retain the construction hypotheses, including the outstanding common-frame and threshold comparisons where used. No ledger changes.

## Nonperturbative work

[Physical target and fixed score](np_score.md) · [evidence](np_evidence.json) · [replay](np_score.py). The author assessment is **62/100**, A1–B2, C2 and D1–E2,
pending independent review. The [domain theorem](common-domain.md)
and [local brackets](physical-brackets.md) concern the selected
physical trajectory. The [common product](common-product.md) and
[local Ward identities](individual-contacts.md) use the same
physical subtraction. [Magnetic transfer (9)](magnetic-transfer.md) identifies
the positive separated square with the physical signed-sector integral. C1 remains open beyond the diagonal
comparison through $N=16$. The [first lowering](first-physical-lift.md)
and [two weight-four maps](fourth-weight-lift.md) have rank one.
The dimension-fourteen projection uses [the top coefficient](physical-decoder.md)
and the actual boundary quotient. The remaining steps are C1, F1,
F2 and G. Existing perturbative results below serve as inputs.

* [Microscopic action](ward-density.md) gives an odd variation of the weighted lattice source polynomial, the contact terms for any number of shells, and an interior first-order representative on each signed sector.
* [Signed extraction](signed-charge.md) isolates the true single unit in the determinant formula and separates mixing and multiple gauge copies. In the reflected convention the three candidate arrows have nominal sector $-1$.
* [An ordered contact](index-contact.md) bounds one antisymmetric double Ward contact between $0.91$ and $1.017$ times the mass mark on every negative overlap kernel after normalization. The absolute sector intensity remains open. Run `python3 -I -B test_np_ward.py` for the finite checks, including four-axis antiperiodic lattices with eight exact zero modes.

* [Localization](local-contact.md) removes the diagonal at fixed period. [The coefficient](contact-limit.md) and [higher contacts](higher-contacts.md) give additive convergence to the same signed mass marks on separated windows, under the original marked estimates. [Exact identities](test_np_comparison.py) include the noncommuting Wilson square and the local curvature bound.

* [Centered equation row](centered-row.md) retains the overlap derivative in the current deletion. With bounded bare weights $u,v,q$ its normalized signed reading is $q(u-v)$ times the mass moment plus vanishing error under the marked estimates. [The field comparison](contact-field.md) tests the finite stencil against ordinary separated currents and pairs. [Deletion checks](test_np_row.py) use exact exterior arithmetic.

* [Magnetic comparison](magnetic-comparison.md) bounds the error in transferring a positive magnetic pair to the physical chiral square by a finite list of movements, local expansions and flux readings at a chosen resolution. The later [magnetic transfer](magnetic-transfer.md) uses a common smearing and the full neutral cut.

* [The cubic source](square-source.md) fixes the running coefficient of the supplied primitive by a current column independent of the vacuum pair. [The link calculation](cubic-link.md) evaluates its bare contact with a positive error bound. [Finite sector projection](cubic-sector.md) isolates the unique cubic in the signed vacuum measurement, including the separate zero-index term. The common-subtraction limit retains the hypotheses of the field construction. See [link](test_np_cubic.py) and [finite group](test_np_hypercubic.py) checks.

* [Unequal distances](unequal-scales.md) gives a polynomial loss in inverse relative separation for the point-field expansion. This supplies the extra triple estimate used by the filtered product under the underlying marked-array hypotheses.

* [Chiral contacts](chiral-contacts.md) derives the pure-source functional at all coincidences and an unsubtracted connected test from order six. [Three profiles](three-profiles.md) cancel both local ambiguities on a single signed gauge copy. This gives the two-branch ratios for a spatially weighted test, leaving the homogeneous torus limit open. [Exact series checks](test_np_chiral.py) go through degree 24.

* [Marginal mass contacts](marginal-mass.md) strengthens the last result using the running mass estimates. The unsubtracted fourth cumulant and the pair weighted by squared distance have no local remainder. One quadratic calibration then suffices at all orders on fixed windows. [Polarization and cumulant tests](test_np_marginal.py) use exact arithmetic.

* [Charge on a source](charge-source.md) gives the same physical charge component on any number of mass marks with one current, including all coincidences in the common calibration. [Resolved powers](resolved-powers.md) constructs a convergent primitive for the square at fixed spatial separation as an energy-bounded form, and for every smooth completed power on vectors. [Checks](test_np_source.py) cover the current spin factors, subtraction and primitive signs.

* [Index-zero test](neutral-test.md) gives an increasing lower bound for the chiral square from two positive opposite-mass readings and a second bound from a fixed current measurement. [Rational intervals](neutral_bounds.py) require supplied enclosures of physical limits. [Tests](test_np_neutral.py) use synthetic positive measures.

* [Axial inversion](axial-inversion.md) isolates all lowering entries on each cut with a bounded inverse. [Index response](index-response.md) gives a single-source version using the index outside a ball. [Three readings](three-readings.md) reduces the remaining three lifts through $N=16$ to scalar differences with denominators tending to four under the field hypotheses. Their physical values remain open. See the [matrix](test_np_axial.py) and [response](test_np_response.py) checks.

* [Spatial primitive](spatial-primitive.md) and [null bands](null-band.md) give energy-bounded primitives for compactly smeared closed fields through weight four modulo their central values under the physical comparison. These primitives can extend to infinity or involve spectral projections. The separate question of strict locality remains. [Finite checks](test_np_null.py) cover the graded signs and spectral decomposition.

* [Periodic patch](periodic-band.md) constructs exactly four plus modes with ordinary periodic links and spin, and a separate invertible patch. [Undivided pair](undivided-pair.md) gives a test for the physical chiral square without a lower bound on the auxiliary vacuum. The terminal marked estimates and the comparison with the physical spin signs are still needed. [Spin checks](test_np_periodic.py) include 30 bare Wilson blocks.

* [Terminal estimate](terminal-four.md) uses the slot weight and four-column saturation to bypass the additional higher-slot decay hypothesis on the variable schedule. [Mass ratio](mass-ratio.md) transfers the fixed-schedule mark to the increasing schedule using one reflected mass sum on the same A lattices. Both routes retain the underlying integration estimates. [Finite checks](test_np_mass_ratio.py) exercise both normalizations.

* [Homogeneous sectors](volume-law.md) bounds the omitted volume after the one local mass subtraction. Under separated transport this yields all fixed-order ratios and the distribution of collisions in terms of one scalar. The scalar and the transport estimate are open. [Checks](test_np_volume.py) include spatial polarization.

* [Low words](low-words.md) recovers a spanning system on every fixed cut from separated fields through $9/2$. [Lift ranks](lift-ranks.md) gives a physical charge reconstruction and a four-rank formula for every drop with quantitative singular value bounds. [A single scale](square-shell.md) fits the chiral subtraction using at most four low insertions, including the shell. The underlying field estimates, numerical ranks and auxiliary comparison remain open. See the [rational evaluation](lift_ranks.py) and [tests](test_np_lift_ranks.py).

* [Mass minors](mass-minors.md) bounds the whole fixed-degree vector of unnormalized fermion insertions by the central coefficients of one mass polynomial, tested on [90 finite frames](test_np_mass_minors.py). [Periodic rows](periodic-rows.md) gives a cutoff bound on the moving equations and identifies the limited null tests needed for the periodic shell comparison, conditional on the common marked estimates.

* [Point recovery](point-recovery.md) controls the error of a local insertion reconstructed from low fields between two heat factors. [Four products](four-products.md) uses just the time direction to read $X^2,SC_4,YX,SU$ on the associated graded cohomology, with common phases for the three charge amplitudes. [Tests](test_np_projections.py) exercise the projections and mixing.

* [Spin reflection](spin-reflection.md) gives an undivided bound for words with periodic spin by reflected readings with four antiperiodic signs. [Periodic testing](periodic-testing.md) transports the local Ward and square identities using this bound. It isolates a single periodic mass-pair signal. [Heat checks](test_np_reflection.py) include double insertions at the same site.

* [Paired density](paired-density.md) estimates the change in both preparations on a second torus with the A scalar compensation, including the extensive scalar error. [Moving pair](moving-pair.md) compares a retained chiral pair to the original bare pair with a depth-dependent estimate. [Exact arithmetic](paired_bounds.py) and [checks](test_np_paired.py) retain all volume factors.

* [Two-point Ward contacts](two-point-ward.md) gives a local numerical subtraction for both supercurrents and stress with an arbitrary single spectator, without any gap. [Polynomial inverses](ward_pairs.py), [column checks](test_np_ward_pairs.py) and [signed-axis ranks](test_np_stress_axes.py) include both divergence constraints. [Sector jets](sector-jets.md) supplies one all-arity subtraction under separate sector thresholds, without a uniform lower bound or integrable inverse threshold.

* [Simultaneous divergences](joint-divergences.md) gives necessary and sufficient lower-list tests at each length, including lists consisting entirely of currents. [Three-slot check](test_np_joint.py) verifies the exceptional finite tensor calculation.

* [Current triples](current-triples.md) verifies the rigid and double divergence tests with two physical current-multiplet spectators under the pre-threshold field hypotheses. [Radial subtraction](radial-subtraction.md) handles continuum spectrum down to zero. [Cone completion](cone-completion.md) supplies an invariant numerator even for a massless axial-current pole. [Exact checks](test_np_cone.py) verify the auxiliary polynomial identities.

* [Local band count](local-band-count.md) gives site bounds for an entire low band and an exponential lower bound on the reduced determinant. [Strip pair](strip-pair.md) has a uniform polarization floor on the periodic patch using only first differences of the zero space. It keeps the marked and AP comparison hypotheses. [Tests](test_np_strip.py) cover aliasing and noncommuting compressions.

* [Real action estimate](action-rate.md) gives the one-sided exponent $2\pi^2$ in the terminal mass units under the indicated integration hypotheses. [Charge scales](charge-scales.md) separates all nonzero lift orders by the exponential rates of singular values in the fitted coupling on one common trajectory. The rates alone do not give the multiplicities. See the [rational count](charge_scales.py) and [tests](test_np_scales.py).

* [Bare normalization](bare-calibration.md) identifies a common ultraviolet mass mark on the original trajectory and computes the conversion at a moving reference. [Periodic vacuum](periodic-vacuum.md) bounds the cost of division on the auxiliary torus and gives a smaller-box ratio subject to the physical transmission estimates. See the [tail](test_np_calibration.py) and [periodic mode](test_np_periodic_vacuum.py) checks.

* [Three spinors](three-spinors.md) reduces the one-point part of the chiral-square comparison to three fixed current probes at the product radius. It retains the two-label expansion and the low-field movement estimates. [Kinematic checks](test_np_three_spinors.py) verify the spin counts, translations and remainder powers.

* [Cubic coefficient row](cubic-row.md) isolates one microscopic column for invariant spinor-current probes, proves its coefficient norm before the equation quotient and gives a zero-index vacuum estimator. Its overlap with a specified physical lift is open. [Rational tests](test_np_cubic_row.py) include the null-direction obstruction.

* [Spinor quotient](spinor-quotient.md) identifies the extra $(2,2)$ grid invariant after taking the equation and derivative quotients. It supplies a further calibration test for a rotationally invariant exterior. [Character and contraction checks](test_np_grid_spinors.py) include both dualities.

* [Adjacent sectors](adjacent-sectors.md) gives the lattice variation and density defect beside every fixed even chiral mass power. Under the physical input estimates the preceding index determines the signed cubic flux in mass units even for an unbounded quadratic contact. [Series tests](test_np_adjacent.py) include an empty sector.

* [Scalar current images](scalar-flux.md) gives conditional ranks three and five for the two individual and joint chiral contractions through six on the physical quotient by derivatives. The small singular value of the top test is comparable to the independent cubic charge coefficient. [Checks](test_np_scalar_flux.py) include all colors and spin weights.

* [Translation descent](translation-square.md) gives a second physical test for lifting weight four, using $p_1,p_2$ and products of the mass and its descendants with $X$ and its descendants. The two-form obstruction satisfies $\Delta=lu-kp$ under the physical expansion hypotheses. [Tests](test_np_translation_square.py) check cuts and signs.

* [Nonzero translation obstruction](translation-obstruction.md) uses the bounded intermediate inverse and the supplied Cartan row to show that $\Delta$ is nonzero in the secondary normalization if $\xi\ne0$, with the same physical hypotheses. Thus $SC_4$ and $X^2$ cannot both vanish there. [Tests](test_np_obstruction.py) read the existing detector.

* [Descendant products](descendant-products.md) proves $k,l\ne0$ by applying the sphere comparison to full closed inputs and projecting only after the lower Taylor terms have been controlled. The two moving limits are $-1,-3/4$ under the existing physical and list hypotheses. [Checks](test_np_descendants.py) include the output subtraction and scaling.

* [First physical arrow](first-arrow.md) gives $d_1Y=-\xi\,dX/(lu-kp)$ in independent line units, where $d$ is the single translation obstruction coefficient. With the physical inputs and nonzero square the denominator cannot vanish. [Tests](test_np_first_arrow.py) cover changes of basis and cancellation.

* [Second obstruction](second-obstruction.md) proves that the constant contraction on the localized five-ghost lines has nonzero class, by two tests of the background. On the physical comparison this identifies a translation isomorphism from $U$ to $(16,4)$. [Alternating probes](test_np_second_obstruction.py) test both restrictions.

* [Weight-four arrow formula](second-arrow.md) yields $a_C(\Delta b+r c)=-p\xi d_U$ on independently calibrated lines, with $r\ne0$. Here $b,c$ read $XC_4,SC_6$ on the dimension-eighteen line. [Checks](test_np_second_arrow.py) include 600 homogeneous identities.

* [Displaced pairs](displaced-pairs.md) and [two triples](two-triples.md) give a [four-point Ward relation](four-point-ward.md) between the two odd products and the even measurements, including when the square of the first target vanishes. It identifies the two exceptional zero tests on that branch under the physical hypotheses. [Finite checks](test_np_four_point.py) treat the signs, power choices and line units.

* [Reflection of filled slabs](slab-moments.md) reduces [the separated volume law at every fixed order](one-pair-volume.md) to a single index-zero two-point reading at half the period under the physical comparison. The half-period limit follows below in Volume transport. The local same-sign subtraction remains open. [Checks](test_np_slab.py) include a slow-mode example.

* [Vacuum sectors under a spin change](spin-sectors.md) bounds the limiting sector densities after every change of signs in the common comparison preparation. It transfers sectorwise local Ward identities and even chiral moments in AP vacuum units on the selected periods. [Finite checks](test_np_spin_sectors.py) include 1,024 sign changes.

* [The signed Gram measurement](signed-gram.md) recovers the full charge on any fixed cut in a nonzero limiting comparison functional. At most two dimension-six scalars affect the first neutral differences. The paired change of Ward rows has relative power suppression even on a small lifting. [Exact checks](test_np_signed_gram.py) include vanishing empty weight.

* [Two neutral pairs](two-neutral-pairs.md) reads the remaining two scalar differences on separated opposite masses and contracted axial currents, both supported on index zero in the ordinary preparation. It includes a fixed-side transfer for neutral marks under the absolute array estimates. [Exact checks](test_np_two_neutral.py) cover exterior signs and the control matrix.

* [Iterating the original equations](iterated-variation.md) differentiates the other forces and subtraction terms through arbitrary compositions in the centered lattice variables. It includes a sectorwise localization estimate. [Cutoff rate](mixed-rate.md) gives a power arbitrarily close to one on the projected channel under the common marked estimates. [Exterior checks](test_np_iterated.py) cover ordered compositions and integrated anticommutators.

* [Three physical mass insertions](three-masses.md) give two successive commutation identities on the top of the physical complex. [Chiral contraction](chiral-contraction.md) uses them to prove exactness of the first lowering on $\ker S_0/\operatorname{im}S_0$ at every weight, assuming the physical inputs and $\xi\ne0$. [Tests](test_np_chiral_contraction.py) include noncommuting projection corrections.

* [Normal forms for higher liftings](mass-strings.md) classifies the physical differential under the nonzero-square and field hypotheses using homology on the filtration cuts. Besides isolated first arrows there are paired arrows of equal or consecutive orders. In the latter case the ratio in mass-related units is $\xi$. [Checks](test_np_mass_strings.py) include a nonsplit extension and a nonzero homotopy correction.

* [Four cut measurements](mass-cut-reading.md) count the length multiplicities by two shell matrices and at most one separated mass per cut. Only the shell blocks are rescaled to suppress the effect of divergent exact terms. [Rational code](mass_cuts.py) and [tests](test_np_mass_cuts.py) include complex readings and measurement error intervals.

* [Separated regularity](separated-regularity.md) bounds the finite-period pair and every derivative uniformly off coincidence. [Volume transport](volume-transport.md) uses all four reflections to prove $J_k\to\xi^k$ and the subtracted homogeneous law under the cited field inputs. The value of $\xi$ and the raw contact $c/V$ are open. [Checks](test_np_transport_bound.py) cover the cancellations and the dimension dependence.

* [Sixth weight](sixth-weight.md) constructs grade-18 and grade-20 first-instanton sources when $XC_4\ne0$ on the graded line. It excludes the positive-grade ghost-zero obstruction at every weight and gives a rank criterion for the whole two-ghost family, under the stated physical assumptions. [Checks](test_np_sixth_weight.py) cover the filtered primitives and the intersection criterion.

* [Sector harmonics](sector-harmonics.md) gives a nonnegative single-sector weight for the first image in bare units, a shape measurement predicting the unweighted ratios and positive higher-sector tests without fitted contacts. [Checks](test_np_sector_harmonics.py) include exact diagonal cancellation in Fourier space.

* [Integrated contact](integrated-contact.md) converts the harmonic measurement to an original supercurrent with the differentiated gauge and overlap densities. The argument includes neighboring and coincident sites, and transfers arbitrarily many ordered contacts at each fixed degree. [Tests](test_np_integrated_contact.py) check shifts and multiple collisions.

* [Force split](force-split.md) separates the three differentiated
  densities in the weighted integral. Under the same field estimates
  the explicit overlap and collar derivatives vanish. The Wilson
  derivative carries the full limit in this prescription.

* [Wilson insertion](wilson-field.md) calibrates the same local
  Wilson derivative with both mass signs. Under the two integrations'
  field estimates it gives $S_-$ amid arbitrary separated physical
  polynomials and in the specified completed products.

* [Wilson moments](wilson-moments.md) replaces every mass slot by
  the explicit Wilson variation in the raw weighted sector reading.
  The comparison includes the unsubtracted fourth cumulant.

* [All four charges](four-charges.md) couples the two handed
  Ward systems on arbitrary finite field cuts. The annular inputs
  are the axial index response and the calibrated Wilson insertions.
  The shifted system has limiting inverse norm at most $1/2$ under
  the stated physical hypotheses. It requires low exterior variations.

* [The complete insertion](complete-insertion.md) gives the centered operator on the entire ket, with a mixed contact for every earlier test. This fixes the input to the three lists at the marked return, including coincident slots. [Exact matrix tests](test_np_complete_insertion.py) at three widths detect both missing contacts.

* [Bounded exterior tests](bounded-probes.md) limits each charge row to $10d$ words of the six bilinears and conserved currents, of length at most $4k+\lfloor k/2\rfloor+3$ for a target allowing $k$ letters. Selection uses unvaried readings. [Exact checks](test_np_bounded_probes.py) include the incidence ranks and color signs.

* [Mass Ward recovery](mass-ward-recovery.md) gives a fixed-shape inverse on any finite cut using only unvaried vacuum measurements and the two mass variations. The mixed translation bracket and the spinor lines suffice for calibration up to phase. This uses physical separated limits and Ward identities. [Tests](test_np_mass_ward.py) check the two endpoint ranks, the 21 and 60 polarizations and the odd-color sign.

* [Vacuum ranks](vacuum-ranks.md) isolates the three low arrows by ordinary unvaried vacuum measurements without high-spin decomposition or a charge normalization. [Rational code](vacuum_ranks.py) computes exact quotient ranks and bounds finite threshold counts with supplied errors. [Tests](test_np_vacuum_ranks.py) use synthetic data.

* [Gaussian windows](window-floor.md) gives the physical local reconstruction and derivative bounds from the selected row data. [Variable reads](adaptive-read.md) sums marked ratios, held scores and distinct rare events even on overlapping marginal lists of one history. [Tests](test_np_windows.py) check ordered mixed derivatives and principal compressions.

* [Physical comparison rows](gauge-completion.md) and [frames](quaternion-frame.md) derive the analytic, sampling and path estimates on the fixed overlap history. [Sector energy](sector-energy.md) and [remote response](remote-response.md) give the other two local real inputs of Spin Gaussian, including affine removal, boundary costs and the derivative constant uniform in the block side. [Alias checks](test_np_completion.py) detect both the wrong principal metric and the wrong counting adjoint.

* [Varying the finer history](schedule-comparison.md) propagates the cutoff comparison to the selected Gaussian and all prescribed jets. [Stationary gauge inputs](stationary-input.md) joins these rows and the physical Haar slice to the existing classical, determinant and interval arguments for changing smoothing index. [Filter checks](test_np_schedule.py) use a momentum plane of the four-dimensional law.

* [Vacuum division](vacuum-window.md) obtains a complex window of inverse terminal volume for the original bare coupling and bounds the compensated Wilson cumulants, given the unmarked preselection estimates. [Pole and series checks](test_np_vacuum_window.py) include conjugate and repeated zeros.

* [Rooted Taylor estimates](rooted-germs.md) prove absolute coefficient and tree-change bounds for the six physical rows, selected inverses, occupied graph, paired trace and both ends on the unmasked regular branch. They bound connected tree cumulants even with full inverses. [Exact tests](test_np_rooted_germs.py) check signed compressions, conditional expectations and the product-law requirement.

* [Bare Wilson rows](bare-rows.md) prove the two-chord estimate on arbitrary links, the short subtraction with the transported initial rows and the order-dependent cost of repeated hits on the same original gauge collar. [Exact checks](test_np_bare_rows.py) include all oriented corners and a two-point model of the derivative identities.

* [One fine gauge](root-gauge.md) removes all polynomial gradients simultaneously and proves the short single-insertion gauge bounds through the last available derivative. [Radial and weight checks](test_np_root_gauge.py) include negative displacements.

* [Deleting default tests](deleted-tests.md) gives one bounded prescription for every term with the raw column, independent incoming projector and aligned compatible compression. It records the real data determining the local integral. [SU(2) checks](test_np_deleted_tests.py) include a change on a non-tree edge with no change of the tree gauge.

* [Physical step](physical-step.md) assembles the actual one-step
  massless integral and its polarized marked bounds, including the
  signed raw lists, a common gauge sample and the sharp estimate
  before the two readings. [Finite test](test_np_physical_step.py)
  checks the joint moment and the multiplicity in restoring exclusions.

* [Same vacuum](same-vacuum.md) derives the selection bounds,
  continues the increasing schedule on the same bare links and
  compares both scalar normalizations per site. [Fixed period](fixed-period.md)
  gives a joint continuum subsequence, a fixed-box comparison on
  all six and twenty-four minimal directions and the integrated
  ordered-shell identity for the full current. [Checks](test_np_fixed_period.py)
  exercise inverse order, congruence, reflections and differentiated
  diagonals. Period-dependent bounds still need a volume argument.

* [Reflection at growing resolution](reflection-rate.md) gives a fixed-period bound on the distance of the full finite current matrices to the positive cone, for every exponent below $1/80$ in the number of integration steps. It retains the centered mass only on the comparison state. [Arithmetic checks](test_np_reflection_rate.py) cover order signs, seam projectors, pair transport and the choice of resolution.

* [Volume limit for the current tests](volume-currents.md) bounds both current frames and their inverses after the cutoff limit. The separated pair estimate keeps the terminal exponent $29/10$ uniformly in the period. [Finite checks](test_np_volume_currents.py) test slab reflections, partitions and the source radius. This step leaves the Ward identities and the vacuum energy open.

* [Magnetic denominators](magnetic-denominators.md) compares the thermal and same-size magnetically twisted integrals up to $\exp(C_\gamma V-\gamma N)$ for $\gamma<\log 2$ in the thermal scalar units. It gives common analytic windows and the signed Wilson derivative before any trace identity. [Checks](test_np_magnetic_denominators.py) include the change of scalar and both seams.

* [Two scale integrals for the Wilson insertion](trace-contrast.md) eliminate scalar contacts at the cutoff. The direct connected response gives $(2\pi^2/3)\log(4/3)$. For a separated tensor generating translations this fixes the trace coefficient on the magnetic difference without a prior trace rank assumption. [Finite controls](test_np_trace_contrast.py) check signs and scalar propagation.

* [One conserved current for both seam laws](separated-currents.md) returns the two exact equations through the same five coordinates. It retains the collar price in the force and estimates the normalized divergence against separated low fields. [Checks](test_np_separated_currents.py) cover the spin multiplicities and every intermediate residual.

* [Opposite fluxes in one box](mixed-normalization.md) calibrates both charged masses by the same positive coefficient and obtains the derivative of the magnetic ratio. Averaging the seam orbit allows the measurement on the scalar quotient. [Checks](test_np_mixed_normalization.py) include a control for unbounded changes of basis.

* [Energy sign](energy-sign.md) bounds the negative part of the
  original flux energy at finite physical period by the inverse
  period times an exponential of the vacuum deficit. It uses
  reflection on the spin circle and a nonnegative moment
  replacement near the singular time plane.

* [Zero selection](zero-selection.md) gives a power bound for the
  pressure difference and integrated absolute energy, summability
  over all period exponents at almost every displacement, and
  zero mixed current mean on the selected four-space limit.

* [Rotation detectors](rotation-detectors.md) separates all
  free jet outputs with bilinear and supercurrent spectators
  and at most one cubic probe. It gives a criterion for an
  exact residual vector action to vanish on every cut.

* [Full divergence](full-divergence.md) gives a cutoff bound for
  the original supercurrent beside fields of all fixed weights,
  including renormalized coincidences internal to a spectator
  list. The separated tests use the same current as the vacuum
  response.

* [Thin frame](thin-frame.md) identifies the dimension of
  the physical separated field space at every cut by its
  independent equation rows and short-distance tests. It
  includes the finite change of coordinates on Wick jets.

* [Local flux](flux-collapse.md) constructs the four local
  odd maps on all separated cuts by merging the shell with the
  field. It bounds the error in their physical measurements and
  keeps the unit coefficient. [Finite checks](test_np_flux_collapse.py)
  include partial clusters joining an exterior label.

* [Plane tests](plane-tests.md) proves convergence of the
  rescaled kernels with all derivatives, and the Ward identities
  for arbitrary jets on a coordinate plane. The residual vector
  test then needs only this restricted Ward identity.
  [Checks](test_np_plane_tests.py) include the two spectral
  inequalities and the Fourier cancellation.

* [Physical brackets](physical-brackets.md) proves the local
  anticommutators on all separated cuts from the mass tests,
  the plane identities and Jacobi. [Rank checks](test_np_physical_brackets.py)
  include the additional signed-rotation coupling.

* [Common physical domain](common-domain.md) derives the
  spectral cone and the normalized algebra of the closed charges,
  with simultaneous approximation of each completed product and
  its total flux. [Finite tests](test_np_common_domain.py) check
  signs, gap order and diagonal exponents. This completes the
  author's B2 assessment. The total flux leaves the internal
  distribution of contact terms open.

* [Local rotations](local-rotations.md) obtains the Spin(4)
  action on the physical field cuts. Six additional tensors
  surviving the zero translation test are detected by their
  moments. [Exact rows](test_np_rotation_rows.py) use unrestricted
  current indices and include the orbital sign checks.

* [Filtered charge](filtered-charge.md) implements the four characters
  on the full returning arrays and bounds their change of basis by
  reflection. It constructs a compatible first cancellation for the
  physical supercharge on every cut and proves the singular exponents
  of its shell measurements. A rank still has to be measured or forced.

* [Current descent](current-descent.md) uses the fixed-history mass
  eigenline to exclude a traceless translation current on the selected
  state. Both gamma traces are nonzero. It fixes the descent on each
  chiral line relative to its trace and the translation normalization.

* [Two scales](two-scales.md) establishes the two physical comparisons
  on every fixed cut by bounding the current column first and using
  the curvature shell in reverse. The supplied ranks then identify
  the diagonal through $N=16$ and leave three possible lowerings
  affecting $n\le4$. Their nonvanishing is a separate question.

* [Nested estimates](nested-estimates.md) controls point expansion on
  the selected state with an extra field on a shrinking outer sphere.
  The outside power loss is independent of the inner order. Local
  angular shells give covariance to the same accuracy.

* [Common product](common-product.md) uses a simultaneous finite part
  for all charges on open inputs. The physical sphere product is
  associative up to filtered homotopy, also for the translation
  descendants. In particular $d_1[YX]=\kappa[XX]$ on the first page.

* [Contact dimension](contact-dimension.md) proves the physical
  dimension bound on completed small clusters in the original
  subtraction. The coarse scalar Taylor terms require the actual
  translation average. A total-diagonal residue gives a finite
  list of fields independent of all exterior words.

* [Individual contacts](individual-contacts.md) gives the local
  distributions for each current against any completed list.
  Its subset formula includes derivatives of the current test,
  a finite recovery of each contact and the iterated charge
  identities. Section 4 matches the sphere product back to the
  same prescription with overlapping spectators.

* [Pure chiral mass](pure-chiral.md) identifies the dotted kernel in physical
  mass coordinates by a summable integer-charge estimate, fixes the relative
  scale on the two matched histories, and evaluates the separated square as
  a nonnegative signed-sector reading with the original denominator.

* [Magnetic floor](magnetic-floor.md) proves a uniform positive pair in
  one periodic magnetic box on the increasing trajectory. It uses a
  four-column graph bound and the actual common A calibration.
  The physical state is still the four-AP limit.

* [Magnetic transfer](magnetic-transfer.md) carries the A null space
  and Ward operations to the probe. The same local subtraction and
  neutral exactness through six give the physical signed reading
  $\xi>0$ in [Pure chiral mass (7)](pure-chiral.md).

* [Angle transport](angle-transport.md) resolves the lowerings on each cut
  with the centered contact transform and all field changes included.
  [First physical lift](first-physical-lift.md) gives the common scalar
  difference $+\xi$, the cubic calibration and the rank-one first
  differential $d_1[Y_{\rm sec}]=-\xi[X]$. Equation (9) also specifies
  the source by top translation and product measurements.

* [Moving a support](moved-support.md) specifies the missing regular term and its actual hit estimate in every use of Local flux, including magnetic comparison. This applies the January 1 main-branch repair. The [test](test_np_moved_support.py) includes multiple witnesses. [Current size](current-size.md) fixes the absolute order of the current column from a physical mass pair. [Long window](long-window.md) gives an error of order $g^{1-o(1)}$ for the merged Wick comparison and $T_j/s_j$, with both $s_j$ and $\alpha_j/s_j$ of size $g^{1+o(1)}$, $g=(\log M)^{-1/2}$. The estimates do not resolve the square of $X$ at the next order.

* [One chart](one-chart.md) transports a smooth separated product at every output grade to common spectator positions. It proves the first test of [Slot transfer](slot-transfer.md). The second test on orders and powers would determine the dimension-fourteen square and both remaining arrows, with no comparison of small singular vectors at the full output grade. [Checks](test_np_one_chart.py) cover alignment, loss exponents and the two upper subtractions.

* [Invariant order](invariant-order.md) eliminates all additional charge estimates from the preceding implication. It suffices to control two orders of the binary product on invariant words using iterated signed differences. The proof lifts symbols using eight overlapping color-frame charts. The [test](test_np_invariant_order.py) checks graded differences before taking zero excess.

* [Marked return](finite-step.md) bounds the number of active letters in a single corrected lattice step. [Punctured jets](punctured-jets.md) recovers order at zero from the nonnegative shifts of distributional Taylor tests. [Checks](test_np_finite_step.py) cover Wick conversion and the extra invariant tests.

* [Open inverses](open-inverses.md) gives forward and dual bounds on the two sides of the marked scale, with the polynomial readings fixed at one terminal level. [Tests](test_np_open_inverses.py) use triangular transports, boundary data and cancellation of total moments.

* [Selected lifts](selected-lifts.md) compares a column and the full linear tuning with inverses on the selected arguments. [Checks](test_np_selected_lifts.py) include low-mode leakage at the next size.

* [Matched powers](matched-powers.md) treats the packing of separated columns and fixes their numerical representatives by translation of paired curvature powers. [The color tests](test_np_matched_powers.py) include the dependence of a partial trace on the number of probes.

* [Dual probes](dual-slots.md) controls the physical projection, current measurements, symmetry change and free cancellation on invariant inputs. [Checks](test_np_dual_slots.py) test both basis changes and dual multiplicities.

* [The physical decoder](physical-decoder.md) handles the top rows at arbitrary weight, including the lower admixtures in a translated singleton. [The low liftings](fourth-weight-lift.md) apply the two selection estimates and give all three source equations. [Tests](test_np_fourth_weight.py) check conversions, cutoffs and signs.

* [Deep returns](deep-returns.md) controls inherited interactions to arbitrary fixed precision. [All losses](all-losses.md) compares every fixed grade of the physical diagonal charge and the separated product after rescaling. [Tests](test_np_all_losses.py) include the conditions for extra rank.

* [Physical ratio](physical-ratio.md) fixes $kp=-4lu$ in independent graded units, recovers $X_*^2=-3SC_*$ in descendant units and extends the physical cohomology conclusion through $n=11/2$. [Checks](test_np_physical_ratio.py).

## The quantum supercharge

Start with [the explicit chain formula](quantum-q.md) and [its implementation](quantum_q.py). It evaluates the full perturbative fan sum on an invariant polynomial. The optional term $k X\lambda$ gives an exact square-zero extension on the entire relative jet complex. It represents just the first possible lowering arrow through $N=10$. The physical value of $k$ and the other lowering terms are open.

* [The first secondary normalization](secondary.md) derives the leading product and homotopy images from the charge on small spaces, without product kernels. Under its operator hypotheses the normalized arrow satisfies $hk=-\xi$ in common units. Matching those hypotheses to physical fields and evaluating the separated square remain open.
* [Simultaneous deformation](deformation.md) gives a necessary and sufficient linear criterion for a nonzero chiral-square deformation with the original perturbative operators. It constructs the full filtered differential under that criterion and shows exactly where further product data can matter. The criterion has not been verified in every weight.
* [Reconstruction from the supercurrent](reduction.md) gives a formula for every entry at fixed cut in terms of separated Schwinger functions. Under the cited physical comparison the reduced normal form through $N=16$ has three unknown coefficients. The Schwinger integrals have not been evaluated here.
* [The pure coefficient extension theorem](pure-extensions.md) shows that chiral multiplication through order two and a square homotopy through order three, **on all jets** in that class, extend to every higher order. Its lowest-degree cohomology argument needs independent review. [Two-chart descent](all-jets.md) supplies a proposed all-jet construction in the absolute formal fan model. It gives $[d,L]=0$, $\{d,H\}=L^2$, $[L,H]=H^2=0$ in the pure class. The test of the chart comparison covers all single even jets through derivative degree four at first order.
* [The finite-order obstruction](order.md) constrains the number of elementary letters a first correction must act on. [The composite-source BV equation](source-bv.md) realizes the first representative including arbitrarily many spectators, and gives a scale test for the physical map. Derivation from the microscopic BV action still requires a field and measure comparison.
* [Separated multiplication](separated.md) studies existence and uniqueness up to homotopy with finitely many selected letters at each perturbative order. [The separated square](separated-square.md) recovers the nonzero $X^2$ test using $q_0,q_1,q_2$ and the one-loop join. It also gives a finite rank-27 criterion independent of the general theorem. The actual physical projection at dimension fourteen still needs the comparison in §4 there.

## Results and limits

1. [Filtered multiplication](filtered.md) derives the physical spherical chain product up to filtered homotopy. The binary proof uses the separated expansion and supersymmetry identities. The associator proof additionally uses unequal-distance and reflected bounds. These are conditional arguments, awaiting independent review.
2. [Weight four](weight-four.md) derives the physical secondary image in a specified normalization and constructs a matric source. The single missing product condition, assuming nonzero chiral square and the cited physical inputs, is to exclude $[X]^2=0$ with $[S][C_4]\ne0$ on the physical associated graded cohomology. A finite model demonstrates why the rank table and filtered algebra alone leave this possibility.
3. [A 14-coordinate test](detector.md) evaluates both raw perturbative products and kills all incoming scalar boundaries. The [two-coordinate physical test](physical-test.md) gives a rate dichotomy on the actual quotient without transporting a marked product through a change of basis. Which rate the physical sphere achieves is open. [The rank bound](tower.md) gives a test for other weights.
4. [Collective contact](contact.md) computes the size law and spatial face and compares two distributions on moduli space. [Normal jets](normal.md) constructs the elementary variation and second response tensors and checks a gauge transfer. [A new representative of the partner](partner.md) eliminates its pure-ghost term by a regular perturbative boundary. [Finite-ball projection](projection.md) computes its gauge compensator for the original source. The subtracted microscopic coefficient is open.
5. [Vacuum sectors](sectors.md) gives an exact one-cube collision test and a signed dilation criterion. The two estimates for the selected measure and a mass-gap implication remain open.
6. [Above weight four](above-four.md) extends the physical calculation to all dimensions at left weights $9/2$ and $5$. Only the two possible sources remain at $9/2$ on the graded cohomology and weight $5$ is empty, subject to the physical field comparison. With invertible chiral action the final cohomology at $11/2$ vanishes too. [Fixed-distance transport](transport.md) locates the sector coefficient defect under an additional finite-period Ward estimate.

## Replay

Use Python 3.10 or newer with assertions enabled and an OpenMP C++ compiler for the full colour ranks. Set BPS to the nonperturbative-lift directory at [86eeab26](https://github.com/lbotao399-stack/Quantum-BPS-Ring/tree/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift). The required files for the detector are listed in its note. The analytic lattice inputs are pinned in the filtered multiplication note. The charge uses [fans.py and pure_bf.py](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f8b7fd7d8711a7ff6f5ccfa1f55a86137fb74ac7/n1/research/overlap_bf_quadratic_jets_20261229) from the sibling directory. Run in this directory.

```sh
python3 -B test_quantum_q.py "$BPS" /tmp/P.json
python3 -B quantum_q.py --first-arrow --check-square /tmp/P.json > /tmp/kX.json
python3 -B secondary.py
python3 -B test_order.py
python3 -B test_pure.py
python3 -B test_charts.py
python3 -B test_deformation.py
python3 -B test_reduction.py
python3 -B separated_square.py --output /tmp/separated_row.json
cmp separated_row.json /tmp/separated_row.json
python3 -B checks.py
python3 -B upper.py
# Full rebuild of the higher-weight ranks
python3 -B upper.py --rebuild /tmp/upper.txt
cmp upper.txt /tmp/upper.txt
python3 -B physical_rows.py
c++ -O2 -std=c++17 -fopenmp ../overlap_quantum_supercharge_rigidity_20261229/highest.cpp -o /tmp/highest
for b in 3 2 1; do OMP_NUM_THREADS=2 /tmp/highest 6 6 "$b"; done
python3 -B residual.py "$BPS" /tmp/residual.json
cmp residual.json /tmp/residual.json
python3 -B detector.py "$BPS" --output /tmp/recomputed.json
cmp detector.json /tmp/recomputed.json
python3 -B normal.py "$BPS" --export /tmp/normal
python3 -B partner.py "$BPS" /tmp/partner
```

The checks cover the finite algebra countermodel, a rational commuting compression example of the collision identity, the scalar perturbative detector, and source-level normal variation tensors. None checks a continuum estimate. See [the run record](replay.txt).

## Next calculations

* Control the two transverse errors in [the separated square §4](separated-square.md) in a common charge basis. Alternatively prove the relative bound (5) of the physical test from normalized shell data, or decide (1) there directly. A bound on the complete higher-loop charge up to a linear change of basis leaves this product comparison open.
* Test the first two orders of the transferred chiral multiplication and the first order of the transferred square homotopy against [the operator conditions](secondary.md).
* Evaluate the elementary response on the full normal Green family and retain the action, BV, measure, surface and coincident contributions with the same subtraction.
* Test relative collisions and macroscopic signed drift in the reduced sectors. A claim at positive mass needs uniformity beyond fixed Taylor orders.
* Extend the symbol-rank test to higher generators. Center sectors, confining strings and microscopic Seiberg–Witten geometry remain longer-term objectives.
