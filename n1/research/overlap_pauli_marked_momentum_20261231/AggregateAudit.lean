import ActualHeatFunctionalSmooth
import ActualMarkedHDerivative
import ActualNativeHeatArcDerivative
import ActualSU2MarkArc
import NormalizedHeatArcMark
import PauliDirectionNorm
import ActualColorWilsonLinear
import ActualFineClippedDerivativeBudget
import ActualFineClippedReads
import ActualFineHDerivativeBudget
import ActualFineHQuartic
import ActualFineSlackDerivativeBudget
import ActualRawColorBilinear
import ActualGroupedPowerBudget
import ActualGroupedSlack
import ActualRadialBlock
import ActualRawGroupedSmooth
import ActualSiteBlockRows
import ActualSiteBlocksHS
import ActualHemisphereCone
import ActualHemisphereDensity
import ActualPauliCapHaar
import ActualPauliExponential
import ActualPauliHaarDensity
import ActualPauliLogHaarProduct
import ActualPauliRadialJacobian
import ActualQuaternionConeJacobian
import ActualQuaternionSphere
import ActualSU2SphereHaar
import PaperStep12SphereInvariance
import PaperStep12SphereMeasure
import ActualPauliSourceIntegral
import ActualPrincipalSU2Log
import ActualRelativeCellSteps
import ActualRelativeCells
import ActualRelativeCrossingBound
import ActualRelativeInternalBound
import ActualRelativeLogHaar
import ActualRelativeReplica
import ActualRelativeSupportedIntegral
import CompactGraphCore
import CompactHeatWords
import CompactPlantDensity
import EnergyGraphPowers
import HeatGraphProfiles
import CompactMixedMomentum
import CompactWordMomentum
import HalfProfilePlant
import JointWordLeibniz
import SchwartzDirectionalShift
import CommonMomentumDomain
import DirectionAverage
import DirectionLinearity
import DirectionalMomentum
import SpacetimeTranslation

#print axioms Paper.Step12SphereInvariance.actual_sphere_rotation
#print axioms Paper.Step12SphereInvariance.radial_cone_preimage
#print axioms Paper.Step12SphereInvariance.sphereMap_continuous
#print axioms Paper.Step12SphereMeasure.actual_area
#print axioms Paper.Step12SphereMeasure.actual_radial
#print axioms Step17Source.Occupied.HardTwo.actualRelativeCap_measurable
#print axioms Step17Source.Occupied.HardTwo.actualRelativeCap_pi
#print axioms Step17Source.Occupied.HardTwo.actual_SU2_chord_sq
#print axioms Step17Source.Occupied.HardTwo.actual_SU2_haar_toSphere
#print axioms Step17Source.Occupied.HardTwo.actual_SU2_hemisphere_density
#print axioms Step17Source.Occupied.HardTwo.actual_SU2_pauli_haar_density
#print axioms Step17Source.Occupied.HardTwo.actual_SU2_supported_pauli_haar
#print axioms Step17Source.Occupied.HardTwo.actual_coarse_supported_cap
#print axioms Step17Source.Occupied.HardTwo.actual_free_cap_product
#print axioms Step17Source.Occupied.HardTwo.actual_logHaar_correlation
#print axioms Step17Source.Occupied.HardTwo.actual_logHaar_expectation
#print axioms Step17Source.Occupied.HardTwo.actual_logHaar_integral
#print axioms Step17Source.Occupied.HardTwo.actual_logHaar_jointCoefficient
#print axioms Step17Source.Occupied.HardTwo.actual_logHaar_pauli_product
#print axioms Step17Source.Occupied.HardTwo.actual_logHaar_read
#print axioms Step17Source.Occupied.HardTwo.actual_logHaar_vacuum_ne
#print axioms Step17Source.Occupied.HardTwo.actual_pauliSource_correlation
#print axioms Step17Source.Occupied.HardTwo.actual_pauliSource_expectation
#print axioms Step17Source.Occupied.HardTwo.actual_pauliSource_integral
#print axioms Step17Source.Occupied.HardTwo.actual_pauli_logHaar_read
#print axioms Step17Source.Occupied.HardTwo.actual_relative_chord_cap
#print axioms Step17Source.Occupied.HardTwo.actual_relative_expectation
#print axioms Step17Source.Occupied.HardTwo.actual_relative_integral
#print axioms Step17Source.Occupied.HardTwo.actual_relative_jointCoefficient
#print axioms Step17Source.Occupied.HardTwo.actual_relative_strict_unit
#print axioms Step17Source.Occupied.HardTwo.actual_relative_support
#print axioms Step17Source.Occupied.HardTwo.actual_relative_vacuum_ne
#print axioms Step17Source.Occupied.HardTwo.actual_relative_weighted_read_cap
#print axioms Step17Source.Occupied.HardTwo.actual_relative_zero_outside
#print axioms Step17Source.Occupied.HardTwo.actual_replica_slice
#print axioms Step17Source.Occupied.HardTwo.actual_sphere_toSU2_haar
#print axioms Step17Source.Occupied.HardTwo.actual_supported_principalLog
#print axioms Step17Source.Occupied.HardTwo.actual_supported_relative_exp
#print axioms Step17Source.Occupied.HardTwo.bSq_continuous
#print axioms Step17Source.Occupied.HardTwo.bSq_hasFDeriv
#print axioms Step17Source.Occupied.HardTwo.bSq_nonneg
#print axioms Step17Source.Occupied.HardTwo.bSq_smul
#print axioms Step17Source.Occupied.HardTwo.cellBits_crossing
#print axioms Step17Source.Occupied.HardTwo.cellBits_internal
#print axioms Step17Source.Occupied.HardTwo.coneDeriv_det
#print axioms Step17Source.Occupied.HardTwo.coneDeriv_matrix
#print axioms Step17Source.Occupied.HardTwo.coneDomain_image
#print axioms Step17Source.Occupied.HardTwo.coneDomain_measurable
#print axioms Step17Source.Occupied.HardTwo.coneDomain_preimage
#print axioms Step17Source.Occupied.HardTwo.coneJacMatrix_det
#print axioms Step17Source.Occupied.HardTwo.coneMap_hasFDeriv
#print axioms Step17Source.Occupied.HardTwo.coneMap_injOn
#print axioms Step17Source.Occupied.HardTwo.coneMap_sq
#print axioms Step17Source.Occupied.HardTwo.coneRoot_hasFDeriv
#print axioms Step17Source.Occupied.HardTwo.coneRoot_pos
#print axioms Step17Source.Occupied.HardTwo.coneRoot_sq
#print axioms Step17Source.Occupied.HardTwo.cone_lintegral_factored
#print axioms Step17Source.Occupied.HardTwo.cone_lintegral_split
#print axioms Step17Source.Occupied.HardTwo.crossing_chord
#print axioms Step17Source.Occupied.HardTwo.crossing_chord_rank
#print axioms Step17Source.Occupied.HardTwo.crossing_square_difference
#print axioms Step17Source.Occupied.HardTwo.decode_crossing_step
#print axioms Step17Source.Occupied.HardTwo.decode_encode
#print axioms Step17Source.Occupied.HardTwo.decode_eq_root
#print axioms Step17Source.Occupied.HardTwo.decode_internal_step
#print axioms Step17Source.Occupied.HardTwo.decode_offset
#print axioms Step17Source.Occupied.HardTwo.decode_only
#print axioms Step17Source.Occupied.HardTwo.decode_tree_iff
#print axioms Step17Source.Occupied.HardTwo.decode_zero
#print axioms Step17Source.Occupied.HardTwo.digit_ne_one_zero
#print axioms Step17Source.Occupied.HardTwo.digit_reinsert
#print axioms Step17Source.Occupied.HardTwo.e4_norm_sq
#print axioms Step17Source.Occupied.HardTwo.encode_decode
#print axioms Step17Source.Occupied.HardTwo.expPrincipalField_measurable
#print axioms Step17Source.Occupied.HardTwo.expPrincipalField_recover
#print axioms Step17Source.Occupied.HardTwo.exp_diag_two
#print axioms Step17Source.Occupied.HardTwo.fundamentalUnitary_continuous
#print axioms Step17Source.Occupied.HardTwo.hemiRoot_radialMap
#print axioms Step17Source.Occupied.HardTwo.hemiSet_measurable
#print axioms Step17Source.Occupied.HardTwo.hemi_root_eq
#print axioms Step17Source.Occupied.HardTwo.hemi_tailSq_lt
#print axioms Step17Source.Occupied.HardTwo.hemisphere_measure_cone
#print axioms Step17Source.Occupied.HardTwo.hemisphere_measure_lintegral
#print axioms Step17Source.Occupied.HardTwo.interior_chord
#print axioms Step17Source.Occupied.HardTwo.interior_chord_rank
#print axioms Step17Source.Occupied.HardTwo.inverse_preimage_punctured
#print axioms Step17Source.Occupied.HardTwo.lieOpenBall_measurable
#print axioms Step17Source.Occupied.HardTwo.liePunctured_measurable
#print axioms Step17Source.Occupied.HardTwo.logHaar_total
#print axioms Step17Source.Occupied.HardTwo.logHaar_traceless_small
#print axioms Step17Source.Occupied.HardTwo.normalizedSphereHaar_rotation
#print axioms Step17Source.Occupied.HardTwo.normalized_hemisphere_density
#print axioms Step17Source.Occupied.HardTwo.pauliExpField_measurable
#print axioms Step17Source.Occupied.HardTwo.pauliFieldRead_measurable
#print axioms Step17Source.Occupied.HardTwo.pauliFieldWrite_continuous
#print axioms Step17Source.Occupied.HardTwo.pauliFieldWrite_read_ae
#print axioms Step17Source.Occupied.HardTwo.pauliHaarDensity_at_zero
#print axioms Step17Source.Occupied.HardTwo.pauliHaarDensity_continuous
#print axioms Step17Source.Occupied.HardTwo.pauliMat_continuous
#print axioms Step17Source.Occupied.HardTwo.pauliMat_exp
#print axioms Step17Source.Occupied.HardTwo.pauliMat_exp_qMatrix
#print axioms Step17Source.Occupied.HardTwo.pauliMat_hermitian
#print axioms Step17Source.Occupied.HardTwo.pauliMat_norm
#print axioms Step17Source.Occupied.HardTwo.pauliMat_owner_basis
#print axioms Step17Source.Occupied.HardTwo.pauliMat_read
#print axioms Step17Source.Occupied.HardTwo.pauliMat_square
#print axioms Step17Source.Occupied.HardTwo.pauliMat_trace
#print axioms Step17Source.Occupied.HardTwo.pauliRadius_continuous
#print axioms Step17Source.Occupied.HardTwo.pauliRadius_nonneg
#print axioms Step17Source.Occupied.HardTwo.pauliRadius_smul
#print axioms Step17Source.Occupied.HardTwo.pauliRadius_sq
#print axioms Step17Source.Occupied.HardTwo.pauliRadius_zero_iff
#print axioms Step17Source.Occupied.HardTwo.pauliRead_continuous
#print axioms Step17Source.Occupied.HardTwo.pauliRead_mat
#print axioms Step17Source.Occupied.HardTwo.pauliSource_vacuum_ne
#print axioms Step17Source.Occupied.HardTwo.physicalPauliLog_measurable
#print axioms Step17Source.Occupied.HardTwo.physicalPauliLog_positive_spec
#print axioms Step17Source.Occupied.HardTwo.physicalPauliLog_principal
#print axioms Step17Source.Occupied.HardTwo.physicalVectorPart_measurable
#print axioms Step17Source.Occupied.HardTwo.positiveHemisphere_measurable
#print axioms Step17Source.Occupied.HardTwo.principalField_at
#print axioms Step17Source.Occupied.HardTwo.principalField_continuousOn
#print axioms Step17Source.Occupied.HardTwo.principalField_measurable
#print axioms Step17Source.Occupied.HardTwo.principalHermitian_norm
#print axioms Step17Source.Occupied.HardTwo.principalHermitian_small
#print axioms Step17Source.Occupied.HardTwo.principalHermitian_traceless
#print axioms Step17Source.Occupied.HardTwo.principalHermitian_unique
#print axioms Step17Source.Occupied.HardTwo.principalLog_exp
#print axioms Step17Source.Occupied.HardTwo.principalLog_skew
#print axioms Step17Source.Occupied.HardTwo.principalLog_traceless
#print axioms Step17Source.Occupied.HardTwo.qCoord_add
#print axioms Step17Source.Occupied.HardTwo.qCoord_continuous
#print axioms Step17Source.Occupied.HardTwo.qCoord_norm
#print axioms Step17Source.Occupied.HardTwo.qCoord_qMatrix
#print axioms Step17Source.Occupied.HardTwo.qCoord_smul
#print axioms Step17Source.Occupied.HardTwo.qLeft_mat
#print axioms Step17Source.Occupied.HardTwo.qLeft_norm
#print axioms Step17Source.Occupied.HardTwo.qMatrix_add
#print axioms Step17Source.Occupied.HardTwo.qMatrix_continuous
#print axioms Step17Source.Occupied.HardTwo.qMatrix_det
#print axioms Step17Source.Occupied.HardTwo.qMatrix_mul_qCoord
#print axioms Step17Source.Occupied.HardTwo.qMatrix_mul_star
#print axioms Step17Source.Occupied.HardTwo.qMatrix_norm
#print axioms Step17Source.Occupied.HardTwo.qMatrix_one
#print axioms Step17Source.Occupied.HardTwo.qMatrix_qCoord
#print axioms Step17Source.Occupied.HardTwo.qMatrix_smul
#print axioms Step17Source.Occupied.HardTwo.qMatrix_sub
#print axioms Step17Source.Occupied.HardTwo.radialDeriv_det
#print axioms Step17Source.Occupied.HardTwo.radialDeriv_matrix
#print axioms Step17Source.Occupied.HardTwo.radialInverse_in_range
#print axioms Step17Source.Occupied.HardTwo.radialInverse_measurable
#print axioms Step17Source.Occupied.HardTwo.radialInverse_radialMap
#print axioms Step17Source.Occupied.HardTwo.radialJacMatrix_det
#print axioms Step17Source.Occupied.HardTwo.radialMap_continuous
#print axioms Step17Source.Occupied.HardTwo.radialMap_hasFDeriv
#print axioms Step17Source.Occupied.HardTwo.radialMap_image
#print axioms Step17Source.Occupied.HardTwo.radialMap_injOn
#print axioms Step17Source.Occupied.HardTwo.radialMap_mem_range
#print axioms Step17Source.Occupied.HardTwo.radialMap_radius
#print axioms Step17Source.Occupied.HardTwo.radialMap_sinc
#print axioms Step17Source.Occupied.HardTwo.radialScale_hasFDeriv
#print axioms Step17Source.Occupied.HardTwo.radial_cone_integral
#print axioms Step17Source.Occupied.HardTwo.radial_image_hemisphere_density
#print axioms Step17Source.Occupied.HardTwo.radius_hasFDeriv
#print axioms Step17Source.Occupied.HardTwo.relativeFree_preserving
#print axioms Step17Source.Occupied.HardTwo.relativeSlice_coarse
#print axioms Step17Source.Occupied.HardTwo.relativeSlice_free
#print axioms Step17Source.Occupied.HardTwo.relativeSlice_measurable
#print axioms Step17Source.Occupied.HardTwo.relativeSlice_read
#print axioms Step17Source.Occupied.HardTwo.relativeSlice_tree
#print axioms Step17Source.Occupied.HardTwo.relative_decode_val
#print axioms Step17Source.Occupied.HardTwo.replicaValue_cell
#print axioms Step17Source.Occupied.HardTwo.sourceChordCap_exact
#print axioms Step17Source.Occupied.HardTwo.sourceChordCap_measurable
#print axioms Step17Source.Occupied.HardTwo.sourceLieCap_measurable
#print axioms Step17Source.Occupied.HardTwo.sourceLieCap_subset
#print axioms Step17Source.Occupied.HardTwo.sphereHaar_mass
#print axioms Step17Source.Occupied.HardTwo.sphereToSU2_continuous
#print axioms Step17Source.Occupied.HardTwo.sphereToSU2_su2ToSphere
#print axioms Step17Source.Occupied.HardTwo.sphere_hemisphere_density
#print axioms Step17Source.Occupied.HardTwo.sphere_left_transport
#print axioms Step17Source.Occupied.HardTwo.splitCone_at
#print axioms Step17Source.Occupied.HardTwo.splitCone_preserving
#print axioms Step17Source.Occupied.HardTwo.su2OfUnitary_fundamental
#print axioms Step17Source.Occupied.HardTwo.su2OfUnitary_measurable
#print axioms Step17Source.Occupied.HardTwo.su2ToSphere_continuous
#print axioms Step17Source.Occupied.HardTwo.su2ToSphere_sphereToSU2
#print axioms Step17Source.Occupied.HardTwo.su2_adjugate_star
#print axioms Step17Source.Occupied.HardTwo.su2_lower_left
#print axioms Step17Source.Occupied.HardTwo.su2_lower_right
#print axioms Step17Source.Occupied.HardTwo.su2_size_nonneg
#print axioms Step17Source.Occupied.HardTwo.su2_size_one
#print axioms Step17Source.Occupied.HardTwo.tail3_continuous
#print axioms Step17Source.Occupied.HardTwo.tailSq_hasFDeriv
#print axioms Step17Source.Occupied.HardTwo.transverseCount_clear
#print axioms Step17Source.Occupied.HardTwo.transverseCount_le
#print axioms Step17Source.Occupied.HardTwo.transverseSet_clear
#print axioms Step17Source.Occupied.HardTwo.treeFixed_second
#print axioms Step17Source.Occupied.HardTwo.treeSlice_fixed
#print axioms Step17Source.Occupied.HardTwo.upperLink_square
#print axioms Step17Source.Occupied.HardTwo.vectorPunctured_measurable
#print axioms Step18Aux.LocalHeat.Arc.absFromH_differentiable
#print axioms Step18Aux.LocalHeat.Arc.actual_coarse_H_arc_deriv
#print axioms Step18Aux.LocalHeat.Arc.actual_fine_H_arc_deriv
#print axioms Step18Aux.LocalHeat.Arc.actual_hop_arc_deriv
#print axioms Step18Aux.LocalHeat.Arc.actual_native_heat_arc_derivatives
#print axioms Step18Aux.LocalHeat.Arc.actual_projector_differentiable
#print axioms Step18Aux.LocalHeat.Arc.actual_rsEval_differentiable
#print axioms Step18Aux.LocalHeat.Arc.adjointDirection_exact
#print axioms Step18Aux.LocalHeat.Arc.adjointDirection_gram
#print axioms Step18Aux.LocalHeat.Arc.adjointDirection_norm
#print axioms Step18Aux.LocalHeat.Arc.adjoint_markArc_deriv
#print axioms Step18Aux.LocalHeat.Arc.adjoint_markArc_mul_deriv
#print axioms Step18Aux.LocalHeat.Arc.arcMatrix_det
#print axioms Step18Aux.LocalHeat.Arc.arcMatrix_unitary
#print axioms Step18Aux.LocalHeat.Arc.arc_derivative_root_bound
#print axioms Step18Aux.LocalHeat.Arc.creatorFromH_differentiable
#print axioms Step18Aux.LocalHeat.Arc.creatorFromH_exact
#print axioms Step18Aux.LocalHeat.Arc.derivativeFactor_exact
#print axioms Step18Aux.LocalHeat.Arc.heatFromH_differentiable
#print axioms Step18Aux.LocalHeat.Arc.markArc_entry_deriv
#print axioms Step18Aux.LocalHeat.Arc.nativeCreatorPath_differentiable
#print axioms Step18Aux.LocalHeat.Arc.nativeRemoverPath_differentiable
#print axioms Step18Aux.LocalHeat.Arc.removerFromH_differentiable
#print axioms Step18Aux.LocalHeat.Arc.removerFromH_exact
#print axioms Step18Aux.LocalHeat.Arc.rsSeries_differentiable
#print axioms Step18Aux.LocalHeat.Arc.scaled_actual_native_heat_arc_derivatives
#print axioms Step18Aux.LocalHeat.Derivative.actual_SU2_H_six_ambient
#print axioms Step18Aux.LocalHeat.Derivative.actual_SU2_ambient_H_derivative_budget
#print axioms Step18Aux.LocalHeat.Derivative.actual_clipped_ambient_direction_budget
#print axioms Step18Aux.LocalHeat.Derivative.actual_clipped_read_direction_budget
#print axioms Step18Aux.LocalHeat.Derivative.actual_fineClippedBlock_sixBound
#print axioms Step18Aux.LocalHeat.Derivative.actual_fineH_sixBound
#print axioms Step18Aux.LocalHeat.Derivative.actual_fineSlackPower_sixBound
#print axioms Step18Aux.LocalHeat.Derivative.actual_fineSlack_sixBound
#print axioms Step18Aux.LocalHeat.Derivative.actual_fineUnclippedBlock_sixBound
#print axioms Step18Aux.LocalHeat.Derivative.actual_rawH_decomp
#print axioms Step18Aux.LocalHeat.Derivative.colorArrayPolar_norm
#print axioms Step18Aux.LocalHeat.Derivative.colorHop_jump
#print axioms Step18Aux.LocalHeat.Derivative.colorHop_norm
#print axioms Step18Aux.LocalHeat.Derivative.colorPolar_entry_bound
#print axioms Step18Aux.LocalHeat.Derivative.colorPolar_exact
#print axioms Step18Aux.LocalHeat.Derivative.colorPolar_norm
#print axioms Step18Aux.LocalHeat.Derivative.colorPolar_smul_right
#print axioms Step18Aux.LocalHeat.Derivative.colorWilsonResponse_add
#print axioms Step18Aux.LocalHeat.Derivative.colorWilsonResponse_norm
#print axioms Step18Aux.LocalHeat.Derivative.colorWilsonResponse_smul
#print axioms Step18Aux.LocalHeat.Derivative.constantH_eq
#print axioms Step18Aux.LocalHeat.Derivative.extractSiteBlock_norm_le
#print axioms Step18Aux.LocalHeat.Derivative.fineDiagonal_norm
#print axioms Step18Aux.LocalHeat.Derivative.fineHMultilinear_apply
#print axioms Step18Aux.LocalHeat.Derivative.fineHQuarticCLM_norm
#print axioms Step18Aux.LocalHeat.Derivative.fineHQuartic_bound
#print axioms Step18Aux.LocalHeat.Derivative.finePolar_exact
#print axioms Step18Aux.LocalHeat.Derivative.finePolar_norm
#print axioms Step18Aux.LocalHeat.Derivative.fineReadMask_norm
#print axioms Step18Aux.LocalHeat.Derivative.fine_SU2_base_norm
#print axioms Step18Aux.LocalHeat.Derivative.pauli_norm_one
#print axioms Step18Aux.LocalHeat.Derivative.quartic_diagonal_derivative_budget
#print axioms Step18Aux.LocalHeat.Derivative.radial_six_fixed_block_cap
#print axioms Step18Aux.LocalHeat.Derivative.rawFineClippedBlock_contDiff
#print axioms Step18Aux.LocalHeat.Derivative.rawFineClippedBlock_exact
#print axioms Step18Aux.LocalHeat.Derivative.rawFineClippedBlock_jet_mask
#print axioms Step18Aux.LocalHeat.Derivative.rawFineClippedBlock_read_agree
#print axioms Step18Aux.LocalHeat.Derivative.rawFineClippedBlock_stops
#print axioms Step18Aux.LocalHeat.Derivative.rawFineClippedBlock_unread_direction_zero
#print axioms Step18Aux.LocalHeat.Derivative.rawFineH_derivative_budget
#print axioms Step18Aux.LocalHeat.Derivative.rawFineH_derivative_zero_above_four
#print axioms Step18Aux.LocalHeat.Derivative.rawFineH_exact
#print axioms Step18Aux.LocalHeat.Derivative.rawFineH_quartic
#print axioms Step18Aux.LocalHeat.Derivative.rawFineSlackPower_vanishAbove
#print axioms Step18Aux.LocalHeat.Derivative.rawFineSlack_vanishAbove_eight
#print axioms Step18Aux.LocalHeat.Derivative.rawH_strict
#print axioms Step18Aux.LocalHeat.Derivative.rawHopping_color
#print axioms Step18Aux.LocalHeat.Derivative.rawSlackPower_strict
#print axioms Step18Aux.LocalHeat.Derivative.six_mul
#print axioms Step18Aux.LocalHeat.Derivative.vanish_mul
#print axioms Step18Aux.LocalHeat.Radial.H_norm_unrestricted
#print axioms Step18Aux.LocalHeat.Radial.actualSlackPower_strict
#print axioms Step18Aux.LocalHeat.Radial.block_cols_mul
#print axioms Step18Aux.LocalHeat.Radial.block_rows_bounded_support
#print axioms Step18Aux.LocalHeat.Radial.block_rows_mul
#print axioms Step18Aux.LocalHeat.Radial.block_rows_pow
#print axioms Step18Aux.LocalHeat.Radial.choose_group_size
#print axioms Step18Aux.LocalHeat.Radial.chosen_group_contraction
#print axioms Step18Aux.LocalHeat.Radial.clippedSlackBlock_actual_fine_reads
#print axioms Step18Aux.LocalHeat.Radial.clippedSlackBlock_global_bound
#print axioms Step18Aux.LocalHeat.Radial.clippedSlackBlock_read_agree
#print axioms Step18Aux.LocalHeat.Radial.clippedSlackBlock_stops
#print axioms Step18Aux.LocalHeat.Radial.clippedSlackPower_closed_support_eq
#print axioms Step18Aux.LocalHeat.Radial.clippedSlackPower_regular_eq
#print axioms Step18Aux.LocalHeat.Radial.clippedSlackPower_selfadjoint
#print axioms Step18Aux.LocalHeat.Radial.clippedSlack_power_cols
#print axioms Step18Aux.LocalHeat.Radial.clippedSlack_power_rows
#print axioms Step18Aux.LocalHeat.Radial.closed_weight_support_regular
#print axioms Step18Aux.LocalHeat.Radial.fineReadSet_finite
#print axioms Step18Aux.LocalHeat.Radial.hsNorm_entry
#print axioms Step18Aux.LocalHeat.Radial.hsNorm_frobenius
#print axioms Step18Aux.LocalHeat.Radial.hsNorm_mul
#print axioms Step18Aux.LocalHeat.Radial.hsNorm_one
#print axioms Step18Aux.LocalHeat.Radial.hsSq_contDiff
#print axioms Step18Aux.LocalHeat.Radial.hsSq_star
#print axioms Step18Aux.LocalHeat.Radial.matrix_contDiff_of_entries
#print axioms Step18Aux.LocalHeat.Radial.radialTrunc_contDiff
#print axioms Step18Aux.LocalHeat.Radial.radialTrunc_eq
#print axioms Step18Aux.LocalHeat.Radial.radialTrunc_hsNorm_le
#print axioms Step18Aux.LocalHeat.Radial.radialTrunc_hsSq_le
#print axioms Step18Aux.LocalHeat.Radial.radialTrunc_outer_zero
#print axioms Step18Aux.LocalHeat.Radial.radialTrunc_star
#print axioms Step18Aux.LocalHeat.Radial.rawAdjoint_contDiff
#print axioms Step18Aux.LocalHeat.Radial.rawAdjoint_eq
#print axioms Step18Aux.LocalHeat.Radial.rawClippedBlock_contDiff
#print axioms Step18Aux.LocalHeat.Radial.rawClippedBlock_global_bound
#print axioms Step18Aux.LocalHeat.Radial.rawClippedPower_contDiff
#print axioms Step18Aux.LocalHeat.Radial.rawClippedPower_eq
#print axioms Step18Aux.LocalHeat.Radial.rawH_contDiff
#print axioms Step18Aux.LocalHeat.Radial.rawH_eq
#print axioms Step18Aux.LocalHeat.Radial.remainder_rows
#print axioms Step18Aux.LocalHeat.Radial.replacedSlackPower_closed_support_eq
#print axioms Step18Aux.LocalHeat.Radial.replacedSlack_cols
#print axioms Step18Aux.LocalHeat.Radial.replacedSlack_rows
#print axioms Step18Aux.LocalHeat.Radial.siteBall_card
#print axioms Step18Aux.LocalHeat.Radial.siteBlock_hsSq_le
#print axioms Step18Aux.LocalHeat.Radial.siteBlock_mul
#print axioms Step19Prep.HeatCore.compactPlantSpan
#print axioms Step19Prep.HeatCore.compactPlantSpan_dense
#print axioms Step19Prep.HeatCore.compactPlantSpan_smooth
#print axioms Step19Prep.HeatCore.compactPlantSpan_time
#print axioms Step19Prep.HeatCore.compactPlant_graph_core
#print axioms Step19Prep.HeatCore.compactPlant_mem_span
#print axioms Step19Prep.HeatCore.compact_backward_time
#print axioms Step19Prep.HeatCore.compact_plant_graph_bound
#print axioms Step19Prep.HeatCore.compact_plant_heat
#print axioms Step19Prep.HeatCore.compact_plant_smooth
#print axioms Step19Prep.HeatCore.compact_plant_tendsto
#print axioms Step19Prep.HeatCore.energyPower
#print axioms Step19Prep.HeatCore.energyPower_domain_anti
#print axioms Step19Prep.HeatCore.energyPower_time_domain
#print axioms Step19Prep.HeatCore.energyPower_zero_apply
#print axioms Step19Prep.HeatCore.energySmoothDomain
#print axioms Step19Prep.HeatCore.heatPowerOp
#print axioms Step19Prep.HeatCore.heatPower_generator_step
#print axioms Step19Prep.HeatCore.heatPower_norm
#print axioms Step19Prep.HeatCore.heatPower_recurrence
#print axioms Step19Prep.HeatCore.heatPower_zero
#print axioms Step19Prep.HeatCore.heat_mem_smooth
#print axioms Step19Prep.HeatCore.heat_power_graph
#print axioms Step19Prep.HeatCore.nextDomain
#print axioms Step19Prep.HeatCore.nextDomain_le
#print axioms Step19Prep.HeatCore.nextPower
#print axioms Step19Prep.HeatCore.nextPower_from_graph
#print axioms Step19Prep.HeatCore.nextPower_graph
#print axioms Step19Prep.HeatCore.powerProfile
#print axioms Step19Prep.HeatCore.powerProfile_bound
#print axioms Step19Prep.HeatCore.powerProfile_continuous
#print axioms Step19Prep.HeatCore.powerProfile_recurrence
#print axioms Step19Prep.HeatCore.powerProfile_zero_eq_heat
#print axioms Step19Prep.HeatCore.scalar_heatPower_bound
#print axioms Step19Prep.Spacetime.all_directionDomain_mem
#print axioms Step19Prep.Spacetime.all_direction_derivatives
#print axioms Step19Prep.Spacetime.all_momentum_linear
#print axioms Step19Prep.Spacetime.averageDomain_mem
#print axioms Step19Prep.Spacetime.average_translation_comm
#print axioms Step19Prep.Spacetime.commonDomain
#print axioms Step19Prep.Spacetime.commonDomain_dense
#print axioms Step19Prep.Spacetime.commonDomain_mem
#print axioms Step19Prep.Spacetime.commonDomain_translation
#print axioms Step19Prep.Spacetime.coordinate
#print axioms Step19Prep.Spacetime.coordinate_decomp
#print axioms Step19Prep.Spacetime.coordinate_momentum_target
#print axioms Step19Prep.Spacetime.coordinate_time
#print axioms Step19Prep.Spacetime.dirAverage
#print axioms Step19Prep.Spacetime.dirAverageLinear
#print axioms Step19Prep.Spacetime.dirAverage_adjoint
#print axioms Step19Prep.Spacetime.dirAverage_apply
#print axioms Step19Prep.Spacetime.dirAverage_bound
#print axioms Step19Prep.Spacetime.dirAverage_dense
#print axioms Step19Prep.Spacetime.dirAverage_deriv
#print axioms Step19Prep.Spacetime.dirAverage_injective
#print axioms Step19Prep.Spacetime.dirAverage_inner_adjoint
#print axioms Step19Prep.Spacetime.dirAverage_inner_right
#print axioms Step19Prep.Spacetime.dirAverage_shift
#print axioms Step19Prep.Spacetime.dirEdge
#print axioms Step19Prep.Spacetime.dirEdge_apply
#print axioms Step19Prep.Spacetime.dirEdge_injective
#print axioms Step19Prep.Spacetime.dirEdge_isUnit
#print axioms Step19Prep.Spacetime.dirEdge_surjective
#print axioms Step19Prep.Spacetime.directionDomain
#print axioms Step19Prep.Spacetime.directionDomain_dense
#print axioms Step19Prep.Spacetime.directionDomain_preserved
#print axioms Step19Prep.Spacetime.directionFlow
#print axioms Step19Prep.Spacetime.directionFlow_add
#print axioms Step19Prep.Spacetime.directionFlow_adjoint
#print axioms Step19Prep.Spacetime.directionFlow_norm
#print axioms Step19Prep.Spacetime.directionFlow_rev
#print axioms Step19Prep.Spacetime.directionFlow_zero
#print axioms Step19Prep.Spacetime.direction_deriv_comm
#print axioms Step19Prep.Spacetime.direction_tendsto_moved
#print axioms Step19Prep.Spacetime.fourAverage
#print axioms Step19Prep.Spacetime.fourAverage_dense
#print axioms Step19Prep.Spacetime.fourAverage_mem
#print axioms Step19Prep.Spacetime.momentum
#print axioms Step19Prep.Spacetime.momentum_add_i_surjective
#print axioms Step19Prep.Spacetime.momentum_adjoint_eq
#print axioms Step19Prep.Spacetime.momentum_apply
#print axioms Step19Prep.Spacetime.momentum_closed
#print axioms Step19Prep.Spacetime.momentum_comm_on_domain
#print axioms Step19Prep.Spacetime.momentum_derivative
#print axioms Step19Prep.Spacetime.momentum_selfAdjoint
#print axioms Step19Prep.Spacetime.momentum_sub_i_surjective
#print axioms Step19Prep.Spacetime.momentum_symmetric
#print axioms Step19Prep.Spacetime.momentum_time_eq_generator
#print axioms Step19Prep.Spacetime.orbit
#print axioms Step19Prep.Spacetime.orbit_add_direction
#print axioms Step19Prep.Spacetime.orbit_continuous
#print axioms Step19Prep.Spacetime.orbit_derivative_add_direction
#print axioms Step19Prep.Spacetime.orbit_derivative_smul_direction
#print axioms Step19Prep.Spacetime.orbit_time
#print axioms Step19Prep.Spacetime.orbit_zero
#print axioms Step19Prep.Spacetime.physical_split
#print axioms Step19Prep.Spacetime.reverseAverage_deriv
#print axioms Step19Prep.Spacetime.shiftedIntegral_deriv
#print axioms Step19Prep.Spacetime.spatialPart
#print axioms Step19Prep.Spacetime.spatialPart_add
#print axioms Step19Prep.Spacetime.spatialPart_continuous
#print axioms Step19Prep.Spacetime.spatialPart_tangent
#print axioms Step19Prep.Spacetime.spatialPart_timeAxis
#print axioms Step19Prep.Spacetime.spatialPart_zero
#print axioms Step19Prep.Spacetime.strong_direction_derivative
#print axioms Step19Prep.Spacetime.strong_direction_derivative_add
#print axioms Step19Prep.Spacetime.strong_direction_derivative_smul
#print axioms Step19Prep.Spacetime.timeAxis
#print axioms Step19Prep.Spacetime.timeAxis_at_time
#print axioms Step19Prep.Spacetime.time_domain_eq
#print axioms Step19Prep.Spacetime.time_momentum_exact
#print axioms Step19Prep.Spacetime.time_momentum_nonneg
#print axioms Step19Prep.Spacetime.translation
#print axioms Step19Prep.Spacetime.translationEquiv
#print axioms Step19Prep.Spacetime.translationEquiv_add
#print axioms Step19Prep.Spacetime.translationEquiv_apply
#print axioms Step19Prep.Spacetime.translationEquiv_strong
#print axioms Step19Prep.Spacetime.translation_add
#print axioms Step19Prep.Spacetime.translation_comm
#print axioms Step19Prep.Spacetime.translation_fixed_word_vacuum
#print axioms Step19Prep.Spacetime.translation_inverse
#print axioms Step19Prep.Spacetime.translation_isometry
#print axioms Step19Prep.Spacetime.translation_star
#print axioms Step19Prep.Spacetime.translation_strong
#print axioms Step19Prep.Spacetime.translation_tangent
#print axioms Step19Prep.Spacetime.translation_timeAxis
#print axioms Step19Prep.Spacetime.translation_unitary
#print axioms Step19Prep.Spacetime.translation_zero
#print axioms Step19Prep.Spacetime.weighted
#print axioms Step19Prep.Spacetime.weighted_add
#print axioms Step19Prep.Spacetime.weighted_bound
#print axioms Step19Prep.Spacetime.weighted_continuous
#print axioms Step19Prep.Spacetime.weighted_inner_adjoint
#print axioms Step19Prep.Spacetime.weighted_integrable
#print axioms Step19Prep.Spacetime.weighted_one
#print axioms Step19Prep.Spacetime.weighted_shift
#print axioms Step19Prep.Spacetime.weighted_smul
#print axioms Step19Prep.Spacetime.weighted_translation_comm
#print axioms Step19Prep.Spacetime.weighted_zero
#print axioms Step19Prep.WordMomentum.compactMomentumStableDomain
#print axioms Step19Prep.WordMomentum.compactSpan_common_domain
#print axioms Step19Prep.WordMomentum.compactSpan_coordinate_domain
#print axioms Step19Prep.WordMomentum.compactSpan_coordinate_image
#print axioms Step19Prep.WordMomentum.compactSpan_coordinate_stable
#print axioms Step19Prep.WordMomentum.compactSpan_momentum_domain
#print axioms Step19Prep.WordMomentum.compactSpan_momentum_image
#print axioms Step19Prep.WordMomentum.compactSpan_orderedGraph
#print axioms Step19Prep.WordMomentum.compact_coordinate_momentum
#print axioms Step19Prep.WordMomentum.compact_normal_generator
#print axioms Step19Prep.WordMomentum.compact_tangent_momentum
#print axioms Step19Prep.WordMomentum.derivativeCompactWord
#print axioms Step19Prep.WordMomentum.derivativeWord
#print axioms Step19Prep.WordMomentum.directionProfile
#print axioms Step19Prep.WordMomentum.directionTest
#print axioms Step19Prep.WordMomentum.directionTest_fderiv
#print axioms Step19Prep.WordMomentum.directionTest_path_derivative
#print axioms Step19Prep.WordMomentum.directionTest_sum
#print axioms Step19Prep.WordMomentum.directionTest_support
#print axioms Step19Prep.WordMomentum.directionTest_tensor
#print axioms Step19Prep.WordMomentum.iteratedFDeriv_lineDeriv
#print axioms Step19Prep.WordMomentum.iteratedLineDeriv_comm
#print axioms Step19Prep.WordMomentum.joint_shift_slope
#print axioms Step19Prep.WordMomentum.lineDeriv_comm
#print axioms Step19Prep.WordMomentum.normalProfile
#print axioms Step19Prep.WordMomentum.normal_plant_right_derivative
#print axioms Step19Prep.WordMomentum.orderedGraph
#print axioms Step19Prep.WordMomentum.orderedGraph_functional
#print axioms Step19Prep.WordMomentum.positiveProfiles
#print axioms Step19Prep.WordMomentum.profileGram_add
#print axioms Step19Prep.WordMomentum.profileGram_smul
#print axioms Step19Prep.WordMomentum.profilePlantCLM
#print axioms Step19Prep.WordMomentum.profilePlantLinear
#print axioms Step19Prep.WordMomentum.profilePlant_add
#print axioms Step19Prep.WordMomentum.profilePlant_smul
#print axioms Step19Prep.WordMomentum.profilePlant_tendsto
#print axioms Step19Prep.WordMomentum.profileWord
#print axioms Step19Prep.WordMomentum.profileWord_wordProfile
#print axioms Step19Prep.WordMomentum.tangentProfile
#print axioms Step19Prep.WordMomentum.tangentProfile_word
#print axioms Step19Prep.WordMomentum.tangent_plant_derivative
#print axioms Step19Prep.WordMomentum.timeVector_coordinate
#print axioms Step19Prep.WordMomentum.totalDirection
#print axioms Step19Prep.WordMomentum.translate_remainder_seminorm
#print axioms Step19Prep.WordMomentum.translate_slope_tendsto
#print axioms Step19Prep.WordMomentum.weighted_line_derivative_difference
#print axioms Step19Prep.WordMomentum.wordProfile
#print axioms Step19Prep.Spacetime.spacePart
