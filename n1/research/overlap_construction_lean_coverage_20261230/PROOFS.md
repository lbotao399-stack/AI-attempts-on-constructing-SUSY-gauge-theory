# Checked components and their premises

The numbers within each heading refer to the local one-based acceptance list in
[CLAUSES.tsv](CLAUSES.tsv). The [source manifest](witnesses.tsv) pins each declaration.
Each entry records only the stated implication. A whole gate needs every clause on
one physically instantiated construction.

## A01

Specify a complete regulated model and its physical boundary prescription

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1 | [`XuGap.actualU1_finite_source_literal`](../../../n1/research/mass_gap_u01_finite_input_20261228/ActualU1FiniteInput.lean#L46) | Unfold the fixed SU(2) source convention into the regulated functional. | The regulator data and their physical boundary interpretation are supplied. |

## A02

Define the compact gauge integral and its exact gauge covariance

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1 | [`XuGap.SeaRoots.product_law`](../../../n1/research/overlap_d01_root_orthogonality_20261230/SeaRoots/Measure.lean#L26) | The product of Haar link laws is preserved by a change of site frames. | This concerns the underlying product measure. The density and insertions must also transform. |
| 2 | [`XuGap.SeaRoots.gauge_integral`](../../../n1/research/overlap_d01_root_orthogonality_20261230/SeaRoots/Measure.lean#L45) | Change variables in the link integral using the original action of the site frames. | Invariance of each composite and every contact term is an additional assertion. |
| 2 | [`XuGap.SeaRoots.invariant_vacuum`](../../../n1/research/overlap_d01_root_orthogonality_20261230/SeaRoots/Law.lean#L20) | The finite vacuum factor is invariant under site rotations. | The other prescribed source coefficients have separate transformation laws. |

## A03

Fix the single-Majorana measure and all Pfaffian signs globally

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1 | [`XuGap.SeaRows.skew_matrix`](../../../n1/research/overlap_d01_projected_sea_rows_20261230/SeaRows/Charge.lean#L47) | Obtain a skew charged matrix from the transpose identity for the input matrix. | The transpose identity and the full family orientation still have to be supplied. |
| 2 | [`XuGap.SeaRoots.turn_pf`](../../../n1/research/overlap_d01_root_orthogonality_20261230/SeaRoots/Orientation.lean#L29) | Compute the determinant factor for the ordered Pfaffian under a gauge frame change. | Gauge-frame consistency alone does not cover the global continuation. |

## A04

Construct every finite-cutoff source coefficient through zero modes

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1 | [`XuGap.ActualFiniteSU2OverlapU01.fixed_source_same_denominator`](../../../n1/research/mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean#L252) | Identify the common denominator of arbitrary finite ordered sources in the fixed massless regulator. | This is an equality of formulas. It cannot establish nonvanishing. |
| 1 | [`XuGap.actualU1_numerator_integrable`](../../../n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1FiniteWellDefined.lean#L42) | Prove integrability of the finite source numerator under the specified test hypotheses. | The admissibility and test assumptions, and the other limits, must remain explicit. |
| 3 | [`WardPfaffianContact.ordered_expansion`](../../../lean/WardPfaffianContact.lean#L58) | Expand the ordered Pfaffian by signed erasure of a position. | Integer-valued algebra. Identify its terms in the regulated functional. |

## A07

Prove a nonzero legitimate physical normalization at each cutoff

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1 | [`XuGap.actual_residual_denominator_positive`](../../../n1/research/mass_gap_u1_post_map140_actual_sources_20261229/XuGap/ActualU1ResidualStageDec30.lean#L99) | Get a strictly positive real part of the normalization by full support and positivity. | Requires a nonnegative gauge density, pointwise positive real vacuum on its active set and a positive reference configuration. |

## A09

Record the exact regulator axial and center-background laws

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 2 | [`CliffordMajoranaGW.luscher_z4_gw_kinetic_invariance`](../../../lean/CliffordMajoranaGW.lean#L678) | Verify the finite chiral kinetic transformation for a Ginsparg–Wilson matrix. | Four by four matrix identity. The index, Jacobian and zero modes still matter. |

## B01

Microscopic locality and faithful physical field content

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1 | [`XuGap.actualU1_admitted_gap`](../../../n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1FiniteWellDefined.lean#L17) | Bound the Wilson kernel in the admitted finite domain. | A kernel bound on that domain is one input to full locality and fidelity. |
| 2 | [`XuGap.actualU1_cutoff_source_literal`](../../../n1/research/mass_gap_u01_finite_input_20261228/ActualU1FiniteInput.lean#L95) | Identify the finite-cutoff source expression at a given stage. | This does not compare every sector along the physical limits. |

## C05

Construct one exact physical gauge-and-gluino blocking map

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 2 | [`PfaffianBlocking.witnessed_split`](../../../lean/PfaffianBlocking.lean#L160) | Factor a Pfaffian after a witnessed shift of columns. | Assumes skewness, additivity and a shift orthogonal to the retained block. The physical blocking and sources are not derived. |

## C09

Match the leading coupling flow to the actual compact regulator

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 2 | [`NovemberAnomalyBridge.su2_majorana_vs_dirac_beta`](../../../lean/NovemberAnomalyBridge.lean#L1395) | Evaluate the SU(2) Majorana and doubled Dirac one-loop coefficients in the specified rational convention. | The actual compact-regulator logarithmic calculation is separate. |

## C14.2

Physical source integrability at the actual parameters in every required norm

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1 | [`XuGap.residual_source_integrable`](../../../n1/research/mass_gap_u1_post_map140_actual_sources_20261229/XuGap/ActualU1ResidualStageDec30.lean#L84) | Integrability of weighted finite source words on a residual stage for continuous rows. | A fixed-stage integral gives no uniform infrared bound at physical resolution. |

## C16

Construct the ultraviolet running-parameter trajectory

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1 | [`NovemberMassShooting.three_knob_contraction_unique`](../../../lean/NovemberMassShooting.lean#L2626) | Uniqueness for the finite tuning recursion under contraction assumptions. | The required self-map, quantitative contraction, physical calibration and existence must be justified on the actual domain. |

## D01.1

Absolute two-point spectral variation on the tensor and ray tests

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1 | [`XuGap.SeaRoots.original`](../../../n1/research/overlap_d01_root_orthogonality_20261230/SeaRoots/Signed.lean#L24) | Match the two-field physical word to the signed mixed row pairing. | Positive residual mass, the prescribed partner row and a common denominator are essential. |
| 2 | [`XuGap.SeaRows.variation_integrable`](../../../n1/research/overlap_d01_projected_sea_rows_20261230/SeaRows/Integrable.lean#L47) | Obtain integrability of the finite spectral variation in the prescribed row model. | Requires continuous rows, continuous block data on the active set, commutation and block bounds. Uniform variation is a separate estimate. |

## D01.2

Complete physical two-point family, including the low spectrum

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1,2 | [`XuGap.SeaRoots.from_roots`](../../../n1/research/overlap_d01_root_orthogonality_20261230/SeaRoots/Application.lean#L21) | Bound total variation for sums of rows at distinct roots by their diagonal budgets. | Positive sea mass and continuous rooted rows. The budget must have the correct scaling as the sea mass vanishes. |
| 1,2 | [`XuGap.SeaRoots.measured`](../../../n1/research/overlap_d01_root_orthogonality_20261230/SeaRoots/Application.lean#L37) | Pass the rooted estimate to the stated finite path packets. | The required uniform packet estimates on the fitted family have to be established. |
| 2 | [`Overlap.CommonSea.double_bound`](../../../n1/research/mass_gap_d01_common_residual_trajectory_20261229/Convolution.lean#L43) | Control the double sum in the registered finite comparison. | The numerical majorants have to be verified for the genuine low-energy family. |
| 3 | [`Overlap.CommonSea.connected_cancellation`](../../../n1/research/mass_gap_d01_common_residual_trajectory_20261229/Charge.lean#L70) | Cancel the indicated connected contribution by differentiating a ratio with a common nonzero factor. | The remaining contact prescription and the complete physical row family must be transported. |

## D08

Positive continuum Hilbert-space and spacetime reconstruction

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1 | [`SUSYCone.spectrum`](../../../n1/research/overlap_spectrum_condition_20261230/ConeDerive.lean#L14) | Derive forward spectral support from the smooth mixed charge algebra. | Presupposes a Poincaré representation and charges. It cannot serve as their construction. |

## D09

Physical local operators, locality and energy-controlled domains

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 2 | [`LocalCore.cyclic`](../../../n1/research/overlap_translation_core_20261230/CoreEnergy.lean#L21) | Upgrade local norm totality to graph approximation for the energy powers. | Translation covariance, vacuum translation invariance and norm totality are supplied. |
| 2 | [`OddLocal.locality`](../../../n1/research/overlap_odd_locality_20261230/OddDerive.lean#L14) | Derive the odd locality law from the reduced physical interface. | Retains even locality, supersymmetric variation and the sector hypothesis. |

## D12

A specified extremal vacuum sector for the charge problem

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1 | [`ChargeLift.lift`](../../../n1/research/overlap_sector_operators_20261230/QlResult.lean#L27) | Lift the vacuum corner to a bounded operator reducing the closed charges and their adjoints. | Needs the mixed-vacuum seed and smooth charge data. |
| 1 | [`CyclicSpectrum.cyclic`](../../../n1/research/overlap_sector_spectrum_20261230/CyEnd.lean#L16) | Realize scalar L² as the entire translation-invariant space of the mixed representation. | Requires the algebra identification and the vacuum readout in that representation. |
| 1 | [`InvariantClosure.full`](../../../n1/research/overlap_invariant_closure_20261230/WtFull.lean#L17) | Identify bounded single-field weak commutants by approximation and prove adjoint stability. | The ambient representation and its locality and spectral inputs must be constructed. |
| 1 | [`PureMoments.factor`](../../../n1/research/overlap_sector_values_20261230/PvEnd.lean#L15) | Construct the chiral product kernels in an extreme state. | Extremality is an input in this branch. No existence of a pure physical state is inferred. |
| 1 | [`SectorPurity.purity`](../../../n1/research/overlap_sector_values_20261230/PuEnd.lean#L26) | Identify extremality with scalar commutant, invariant line, mixing and cluster criteria. | Requires the mixed-vacuum seed, grading, locality and a unit vacuum. It does not choose a physical sector. |
| 1 | [`SectorSpectrum.spectrum_model`](../../../n1/research/overlap_sector_spectrum_20261230/GsEnd.lean#L18) | Construct the compact spectrum, its vacuum measure and densities for dominated positive functionals. | Uses a unit vacuum, Seed and Graded. A compact probability model does not by itself construct the sector theories. |

## E07.2

Unrestricted normalized defect on the physical trajectory

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1 | [`E07.Review.assigned_tests`](../../../n1/research/overlap_e07_physical_scope_20261229/AssignmentTests.lean#L17) | Transport the assigned tests in the finite review calculation. | The physical source family, weights and summability need a separate argument. |
| 2 | [`E07.Review.common_list`](../../../n1/research/overlap_e07_physical_scope_20261229/AssignmentTests.lean#L39) | Transport a norm error to a common list by a summed majorant. | The physical rough-box estimates and limiting comparison are still needed. |
| 4 | [`E07.Review.calibrated_residual`](../../../n1/research/overlap_e07_physical_scope_20261229/AssignmentTests.lean#L67) | Compute the residual after calibration in the finite identity. | The size and decay of this residual must be bounded on the actual family. |

## E10.2

Both renormalized field equations and all composite contacts

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1 | [`XuGap.MeasuredWard.measured_list`](../../../n1/research/overlap_adjoint_20261205/MeasuredEquations/MeasuredWard.lean#L103) | Pass graded equation insertions to a measured list under the algebraic Ward hypotheses. | One must supply the two physical equations and justify the operations on the same functional. |
| 2 | [`XuGap.MeasuredWard.contact_forest`](../../../n1/research/overlap_adjoint_20261205/MeasuredEquations/MeasuredForest.lean#L101) | Telescope a finite forest of contact contributions. | Supply the local step and support laws and justify passage to all required composites. |
| 3 | [`XuGap.MeasuredWard.coefficient_control`](../../../n1/research/overlap_adjoint_20261205/MeasuredEquations/MeasuredBounds.lean#L82) | Derive a coefficient bound from the stated low and high estimates. | The scalar premises must be obtained in the current channel. |

## E11

Prove separated supersymmetry Ward identities for every physical insertion

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1 | [`CurrentBalance.derive`](../../../n1/research/overlap_current_conservation_20261230/BalanceDerive.lean#L15) | Derive the conserved current label relations and dimension bounds from the reduced interface. | Presupposes continuum field and charge laws. Separated renormalized insertions still require a source-level derivation. |

## E12.2

The full normalized transformation and its operator mixing

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 2 | [`Overlap.Conditional.combinations`](../../../n1/research/overlap_e12_conditional_actions_20261229/ConditionalSplit.lean#L16) | Separate the two formal linear combinations for the gauge and gluino actions. | The physical transformations and the coefficients entering both combinations are inputs. |
| 3 | [`Overlap.Conditional.transport_intertwines`](../../../n1/research/overlap_e12_conditional_actions_20261229/ConditionalSplit.lean#L58) | Transport the response through a change with a left inverse. | Construct the admissible change and identify the normalized generator. |

## E14.2

The normalized stress tensor, improvements, generators and vacuum energy

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 2 | [`LocalStress.stress_from_one`](../../../n1/research/overlap_stress_translation_20261230/Plateau.lean#L26) | Recover the stress translation clause, including its plateau tests, from the one-insertion action. | Presupposes a local Ward action, charge algebra and field hypotheses with the prescribed normalization. |

## E15.1

Consistency of the local odd bracket and displacement

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 2 | [`CurrentBalance.mixed`](../../../n1/research/overlap_current_conservation_20261230/BalanceMixed.lean#L16) | Compute the mixed odd bracket on field labels as the normalized displacement. | Uses the operator algebra in the reduced input. The source-level displacement coefficient remains open. |

## F02

Infrared limit of the supercharge operators

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1 | [`LocalCharge.exchange_on_core`](../../../n1/research/overlap_ordered_charge_products_20261230/UniformConclusionProof.lean#L15) | Control localized charge products on local vectors in every energy norm, including one moving slot. | Requires the common fast-growing schedule, single-field action, vacuum estimates, energy bounds and global rows. |
| 2 | [`WeakWard.ward`](../../../n1/research/overlap_weak_charge_ward_20261230/WkWard.lean#L18) | Obtain the local graded action for all allowed clocks and causal plateaux. | The input uses sequences converging in local matrix elements. A statement about the action alone does not prove strong charge convergence. |
| 3 | [`WeakWard.vacuum`](../../../n1/research/overlap_weak_charge_ward_20261230/WkVacuum.lean#L28) | Reduce graph estimates on local words to the vacuum estimate with the same weights. | The infrared estimate on the vacuum is still required. |

## F03

Time independence and absence of charge leakage

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1 | [`WeakWard.independent`](../../../n1/research/overlap_weak_charge_ward_20261230/WkDrop.lean#L29) | Prove clock independence of the localized action in the indicated region. | Pass to the global charge and control the spatial boundary separately. |

## F04

Closability and Majorana adjoint relations

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1 | [`ChargeLift.domains`](../../../n1/research/overlap_sector_operators_20261230/QlDomains.lean#L25) | Identify the adjoint of a closed charge with the signed conjugate closure. | Needs smooth duality, the diagonal mixed algebra, compact variations and the mixed-vacuum seed. |
| 2 | [`ChargeLift.cores`](../../../n1/research/overlap_sector_operators_20261230/QlEnd.lean#L16) | Get a common local graph core for the closure and its Hilbert adjoint. | The smooth charge data and the physical seed are inputs. |

## F05

One dense invariant domain for charge products

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1 | [`LocalCore.joint`](../../../n1/research/overlap_translation_core_20261230/CoreJoint.lean#L15) | Simultaneous graph approximation for finite lists of polynomials in translation generators. | A stable total subspace is supplied. Charge and field products require further domain control. |
| 2 | [`LocalCharge.exchange_on_core`](../../../n1/research/overlap_ordered_charge_products_20261230/UniformConclusionProof.lean#L15) | Justify exchange with ordered words when moving positions have distinct indices. | The graph estimates for the vacuum and one-field action must hold on the actual schedule. |

## F06

Correct supersymmetry action on the physical observable algebra

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1 | [`WeakWard.ward`](../../../n1/research/overlap_weak_charge_ward_20261230/WkWard.lean#L18) | Recover the full smooth single-label graded action from the local matrix limits and field data. | The global charge variation and the tower of local matrix limits must still be proved. |
| 2 | [`WeakWard.ordered`](../../../n1/research/overlap_weak_charge_ward_20261230/WkOrdered.lean#L13) | Transport the error through an ordered list with the individual parities. | Uses the localized one-field law. The physical contacts require their own derivation. |

## F07

Spinor covariance and translation compatibility of the charges

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 2 | [`ChargeLift.shift`](../../../n1/research/overlap_sector_operators_20261230/QlMove.lean#L17) | Establish translation transport for the row on the local domain under the stated hypotheses. | A smooth-domain argument does not identify the domains of every closed physical transform. |

## F09

Same-chirality algebra and the allowed surface/topological terms

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 3 | [`CurrentBalance.anti`](../../../n1/research/overlap_current_conservation_20261230/ChargeExpansion.lean#L42) | Verify the same-chirality consistency relation for field variations. | The charge algebra is supplied. This direction cannot prove the operator anticommutator. |

## F10

A supersymmetric vacuum in the constructed theory

| Clauses | Declaration | Proved component | Retained input or limit |
| --- | --- | --- | --- |
| 1,2 | [`ChargeLift.kills`](../../../n1/research/overlap_sector_operators_20261230/QlFixed.lean#L26) | Show both charge families annihilate translation-fixed smooth vectors. | Uses smooth duality and the diagonal mixed anticommutator with the given physical momentum. No energy shift is introduced. |
| 1 | [`VacuumBalance.vacuum`](../../../n1/research/overlap_vacuum_recovery_20261230/VacuumDerive.lean#L15) | Recover the vacuum clauses, including the charge action, from the reduced interface. | Requires the stated sector and field hypotheses. The limiting charges and their domain are not constructed here. |
