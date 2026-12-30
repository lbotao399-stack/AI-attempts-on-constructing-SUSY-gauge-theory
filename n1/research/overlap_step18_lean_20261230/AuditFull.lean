import RPLimit
import ScalarCorrection
import CanonicalWords
import GradedPhases
import SourceGram
import CompactCore
import CompactTensor
import SchwartzTensor
import CompactCutoff
import CutoffConvergence
import ActualRPLimit
import HilbertCore
import VacuumNormalization
import CanonicalCompletion
import SchwartzGramContinuity
import CompactGramLimit
import CanonicalOSFlow
import ActualWordFlow
import CanonicalSourceFlow
import ActualReconstruction
import ActualCompactRPLimit
import SourceComparisonTail
import Step16CompactBinding
import ActualCompactReconstruction
import TargetReflection
import TargetReflectionInvolution
import SchwartzTranslationContinuity
import HierarchyTranslationLaws
import PhysicalCompactReconstruction

/-! Combined declaration audit, deduplicated from independent component audits. -/
#print axioms Paper.CanonicalOS.bounded_doubling
#print axioms Paper.CanonicalOS.continuous_of_gram
#print axioms Paper.CanonicalOS.flow_unique
#print axioms Paper.CanonicalOS.lift_inner
#print axioms Paper.CanonicalOS.norm_square
#print axioms Paper.CanonicalOS.realize_translations
#print axioms Paper.CanonicalOS.spaceLift_isometry
#print axioms Paper.CanonicalOS.spaceLift_pair
#print axioms Paper.CanonicalOS.space_extension
#print axioms Paper.CanonicalOS.space_plants_continuous
#print axioms Paper.CanonicalOS.strong_from_plants
#print axioms Paper.CanonicalOS.timeLift_bounded
#print axioms Paper.CanonicalOS.timeLift_contract
#print axioms Paper.CanonicalOS.timeLift_pair
#print axioms Paper.CanonicalOS.time_extension
#print axioms Paper.CanonicalOS.time_plants_continuous
#print axioms Paper.CanonicalOS.vacuum_space_fixed
#print axioms Paper.CanonicalOS.vacuum_time_fixed
#print axioms Step18.Canonical.CompactHalfWord
#print axioms Step18.Canonical.CompactHalfWord.translateNonnegative
#print axioms Step18.Canonical.CompactHalfWord.translateNonnegative_add
#print axioms Step18.Canonical.CompactHalfWord.translateNonnegative_zero
#print axioms Step18.Canonical.Configuration
#print axioms Step18.Canonical.HalfWord
#print axioms Step18.Canonical.HalfWord.compactCutoff
#print axioms Step18.Canonical.HalfWord.translateNonnegative
#print axioms Step18.Canonical.HalfWord.translateNonnegative_add
#print axioms Step18.Canonical.HalfWord.translateNonnegative_zero
#print axioms Step18.Canonical.HalfWord.translateNormal
#print axioms Step18.Canonical.Hierarchy
#print axioms Step18.Canonical.JointTensor.empty_empty
#print axioms Step18.Canonical.JointTest
#print axioms Step18.Canonical.Word.InSlab
#print axioms Step18.Canonical.Word.Positive
#print axioms Step18.Canonical.Word.positive_translate
#print axioms Step18.Canonical.Word.positive_translate_normal
#print axioms Step18.Canonical.Word.translate
#print axioms Step18.Canonical.Word.translate_add
#print axioms Step18.Canonical.Word.translate_zero
#print axioms Step18.Canonical.actualJointTensor
#print axioms Step18.Canonical.actual_compactGram_tendsto
#print axioms Step18.Canonical.chargeConvention
#print axioms Step18.Canonical.chiralBilinearMatrix_explicit
#print axioms Step18.Canonical.compSubConst_continuous
#print axioms Step18.Canonical.compSubConst_seminorm_difference
#print axioms Step18.Canonical.compSubConst_tendsto_zero
#print axioms Step18.Canonical.compactCutoff
#print axioms Step18.Canonical.compactCutoff_apply
#print axioms Step18.Canonical.compactCutoff_eventually_on_ball
#print axioms Step18.Canonical.compactCutoff_eventually_pointwise
#print axioms Step18.Canonical.compactCutoff_hasCompactSupport
#print axioms Step18.Canonical.compactCutoff_one_on_ball
#print axioms Step18.Canonical.compactCutoff_support_subset
#print axioms Step18.Canonical.compactCutoff_tendsto
#print axioms Step18.Canonical.compactSourceGram
#print axioms Step18.Canonical.compactSourceGram_empty
#print axioms Step18.Canonical.compactSourceGram_eq
#print axioms Step18.Canonical.compactSourceGram_vacuum
#print axioms Step18.Canonical.compactTensor
#print axioms Step18.Canonical.compactTensor_apply
#print axioms Step18.Canonical.compactTensor_empty_empty
#print axioms Step18.Canonical.compactTensor_hasCompactSupport
#print axioms Step18.Canonical.compact_coordinate_bound
#print axioms Step18.Canonical.compact_positive_margin
#print axioms Step18.Canonical.compact_product_support
#print axioms Step18.Canonical.crossingSign
#print axioms Step18.Canonical.crossingSign_symm
#print axioms Step18.Canonical.cutoffDefect_scale
#print axioms Step18.Canonical.cutoff_defect_uniform_derivative
#print axioms Step18.Canonical.cutoff_error_derivative_zero
#print axioms Step18.Canonical.cutoff_error_seminorm_rate
#print axioms Step18.Canonical.cutoff_error_uniform_weight
#print axioms Step18.Canonical.emptyCompactHalfWord
#print axioms Step18.Canonical.emptyHalfWord
#print axioms Step18.Canonical.emptyTest
#print axioms Step18.Canonical.emptyTest_apply
#print axioms Step18.Canonical.emptyTest_hasCompactSupport
#print axioms Step18.Canonical.emptyWord
#print axioms Step18.Canonical.emptyWord_positive
#print axioms Step18.Canonical.even_removed_phase
#print axioms Step18.Canonical.even_reversal_phase
#print axioms Step18.Canonical.fieldOdd
#print axioms Step18.Canonical.fieldOdd_true_iff
#print axioms Step18.Canonical.field_reflection_sum_involutive
#print axioms Step18.Canonical.finite_compact_eventual_slab
#print axioms Step18.Canonical.finite_compact_upper_bound
#print axioms Step18.Canonical.fixed_defect_derivative_bound
#print axioms Step18.Canonical.flip
#print axioms Step18.Canonical.flip_apply
#print axioms Step18.Canonical.flip_flip
#print axioms Step18.Canonical.gramTest_apply
#print axioms Step18.Canonical.growingBump
#print axioms Step18.Canonical.halfGram
#print axioms Step18.Canonical.halfGram_compactCutoff_tendsto
#print axioms Step18.Canonical.halfGram_vacuum
#print axioms Step18.Canonical.internal_phase_sign
#print axioms Step18.Canonical.normalShift
#print axioms Step18.Canonical.normalShift_apply
#print axioms Step18.Canonical.oddCount
#print axioms Step18.Canonical.oddCount_append
#print axioms Step18.Canonical.oddCount_nil
#print axioms Step18.Canonical.oddCount_reverse
#print axioms Step18.Canonical.productBound
#print axioms Step18.Canonical.productBound_continuous
#print axioms Step18.Canonical.productBound_zero_left
#print axioms Step18.Canonical.productBound_zero_right
#print axioms Step18.Canonical.productSchwartz
#print axioms Step18.Canonical.productSchwartz_seminorm_le
#print axioms Step18.Canonical.productSchwartz_sub
#print axioms Step18.Canonical.productSchwartz_tendsto
#print axioms Step18.Canonical.reflectPoint
#print axioms Step18.Canonical.reflectPoint_apply
#print axioms Step18.Canonical.reflectPoint_normalShift
#print axioms Step18.Canonical.reflectPoint_reflectPoint
#print axioms Step18.Canonical.reflectPoint_sub_flip
#print axioms Step18.Canonical.reflectTest
#print axioms Step18.Canonical.reflectTest_apply
#print axioms Step18.Canonical.reflectedTest
#print axioms Step18.Canonical.reflectedTest_apply
#print axioms Step18.Canonical.reflectedTest_continuous
#print axioms Step18.Canonical.reflectedTest_empty
#print axioms Step18.Canonical.reflectedTest_hasCompactSupport
#print axioms Step18.Canonical.reflectedTest_involutive
#print axioms Step18.Canonical.reflectedTest_negative
#print axioms Step18.Canonical.reflectedTest_translate
#print axioms Step18.Canonical.reflectedTest_translate_normal
#print axioms Step18.Canonical.reflectionCoeff
#print axioms Step18.Canonical.reflectionCoeff_grade
#print axioms Step18.Canonical.reversalSign
#print axioms Step18.Canonical.reversalSign_eq
#print axioms Step18.Canonical.reverseFlipCLE
#print axioms Step18.Canonical.reverseFlipCLE_apply
#print axioms Step18.Canonical.reverseFlipLinear
#print axioms Step18.Canonical.reverseReflect
#print axioms Step18.Canonical.reverseReflectHomeomorph
#print axioms Step18.Canonical.reverseReflect_continuous
#print axioms Step18.Canonical.reverseReflect_involutive
#print axioms Step18.Canonical.schwartzTensor
#print axioms Step18.Canonical.schwartzTensor_apply
#print axioms Step18.Canonical.schwartzTensor_tendsto
#print axioms Step18.Canonical.schwartzTensor_translate
#print axioms Step18.Canonical.sourceGram
#print axioms Step18.Canonical.sourceGram_empty
#print axioms Step18.Canonical.sourceGram_tendsto
#print axioms Step18.Canonical.sourceGram_translate_continuous
#print axioms Step18.Canonical.sourceGram_translate_relative
#print axioms Step18.Canonical.sourceSpinReflectionConvention
#print axioms Step18.Canonical.source_phase_cancel
#print axioms Step18.Canonical.splitCLE
#print axioms Step18.Canonical.splitLinear
#print axioms Step18.Canonical.targetBilinearReflection
#print axioms Step18.Canonical.targetLabelReflection
#print axioms Step18.Canonical.targetSpinReflection_explicit
#print axioms Step18.Canonical.targetSpinReflection_involutive
#print axioms Step18.Canonical.tensor_weighted_term
#print axioms Step18.Canonical.translateHomeomorph
#print axioms Step18.Canonical.translateTest
#print axioms Step18.Canonical.translateTest_add
#print axioms Step18.Canonical.translateTest_apply
#print axioms Step18.Canonical.translateTest_continuous
#print axioms Step18.Canonical.translateTest_hasCompactSupport
#print axioms Step18.Canonical.translateTest_zero
#print axioms Step18.Canonical.word_source_phase_cancel
#print axioms Step18Prep.CompactRPSourceData.positive
#print axioms Step18Prep.CompactRPSourceData.positiveCore
#print axioms Step18Prep.CompactRPSourceData.unit
#print axioms Step18Prep.PSD_of_word_approx
#print axioms Step18Prep.RPSourceData.positive
#print axioms Step18Prep.Step16CompactData.hierarchy_agrees
#print axioms Step18Prep.Step16CompactData.rpData
#print axioms Step18Prep.Step16CompactData.volume_limit
#print axioms Step18Prep.actualCanonicalLocalPSD
#print axioms Step18Prep.actualCanonicalPSD_allPeriods
#print axioms Step18Prep.actualCorrectedPlanePSD
#print axioms Step18Prep.allPlanesCorrected
#print axioms Step18Prep.canonicalEventuallyVolume
#print axioms Step18Prep.canonicalFixedThenVolume
#print axioms Step18Prep.canonicalScheduleFixedThenVolume
#print axioms Step18Prep.compactRawGram_restriction
#print axioms Step18Prep.compactTest_type_eq
#print axioms Step18Prep.comparisonAbsorbVanishing
#print axioms Step18Prep.correctedSourceUnit
#print axioms Step18Prep.correction_inner
#print axioms Step18Prep.empty_translateNormal
#print axioms Step18Prep.finitePSD_limit
#print axioms Step18Prep.finitePSD_of_approx
#print axioms Step18Prep.fixedPeriodPSD
#print axioms Step18Prep.fixedTail_vanish
#print axioms Step18Prep.growingScaleTail_vanish
#print axioms Step18Prep.physicalTranslationRegularity
#print axioms Step18Prep.reconstructOfCompactSourceData
#print axioms Step18Prep.reconstructOfSourceData
#print axioms Step18Prep.reconstructPhysicalCompact
#print axioms Step18Prep.scalarCorrectedKernel
#print axioms Step18Prep.tendsto_compactRawGram
#print axioms Step18Prep.tendsto_rawHalfGram
#print axioms Step19Prep.Actual.CorrelationInput.translations
#print axioms Step19Prep.Actual.correlationInputOfBound
#print axioms Step19Prep.Actual.emptyWord_translate
#print axioms Step19Prep.Actual.empty_spaceShift
#print axioms Step19Prep.Actual.empty_timeShift
#print axioms Step19Prep.Actual.flip_timeVector
#print axioms Step19Prep.Actual.flip_transverse
#print axioms Step19Prep.Actual.realize
#print axioms Step19Prep.Actual.shifts_commute
#print axioms Step19Prep.Actual.source_space_continuous
#print axioms Step19Prep.Actual.source_space_invariance
#print axioms Step19Prep.Actual.source_time_balance
#print axioms Step19Prep.Actual.source_time_continuous
#print axioms Step19Prep.Actual.spaceShift_add
#print axioms Step19Prep.Actual.spaceShift_zero
#print axioms Step19Prep.Actual.timeShift_add
#print axioms Step19Prep.Actual.timeShift_zero
#print axioms Step19Prep.Actual.timeVector_add
#print axioms Step19Prep.Actual.timeVector_axis
#print axioms Step19Prep.Actual.timeVector_continuous
#print axioms Step19Prep.Actual.timeVector_zero
#print axioms Step19Prep.Canonical.completion
#print axioms Step19Prep.Canonical.domain
#print axioms Step19Prep.Canonical.domain_dense
#print axioms Step19Prep.Canonical.finite_word_inner
#print axioms Step19Prep.Canonical.inner_words
#print axioms Step19Prep.Canonical.normalized_source_translation_flow
#print axioms Step19Prep.Canonical.null_cancels
#print axioms Step19Prep.Canonical.null_iff
#print axioms Step19Prep.Canonical.quotient_dense
#print axioms Step19Prep.Canonical.source_translation_flow
#print axioms Step19Prep.Canonical.vacuum
#print axioms Step19Prep.Canonical.vacuum_mem_domain
#print axioms Step19Prep.Canonical.vacuum_nonzero
#print axioms Step19Prep.Canonical.vacuum_norm
#print axioms Step19Prep.Canonical.vacuum_norm_from_target_limit
#print axioms Step19Prep.Canonical.word_mem_domain
#print axioms Step19Prep.Completion.NullQuotient
#print axioms Step19Prep.Completion.domain
#print axioms Step19Prep.Completion.domain_dense
#print axioms Step19Prep.Completion.domain_representative
#print axioms Step19Prep.Completion.finite_list_inner
#print axioms Step19Prep.Completion.finite_list_null_cancels
#print axioms Step19Prep.Completion.finite_list_null_iff
#print axioms Step19Prep.Completion.norm_sq
#print axioms Step19Prep.Completion.nullSpace
#print axioms Step19Prep.Completion.null_iff_pairing_zero
#print axioms Step19Prep.Completion.null_iff_re_pairing_zero
#print axioms Step19Prep.Completion.null_pairing_left
#print axioms Step19Prep.Completion.null_pairing_right
#print axioms Step19Prep.Completion.pairing_respects_quotient
#print axioms Step19Prep.Completion.plant_add_of_rows
#print axioms Step19Prep.Completion.plant_smul_of_rows
#print axioms Step19Prep.Completion.plant_zero_of_row
#print axioms Step19Prep.Completion.quotientEmbedding
#print axioms Step19Prep.Completion.quotientEmbedding_dense
#print axioms Step19Prep.Completion.quotientEmbedding_injective
#print axioms Step19Prep.Completion.quotientEmbedding_mk
#print axioms Step19Prep.Completion.quotientEmbedding_range
#print axioms Step19Prep.Completion.quotientEquivDomain
#print axioms Step19Prep.Completion.quotientEquivDomain_mk
#print axioms Step19Prep.Completion.quotientInner
#print axioms Step19Prep.Completion.quotientInner_definite
#print axioms Step19Prep.Completion.quotientInner_mk
#print axioms Step19Prep.Completion.relation_of_word_pairings
#print axioms Step19Prep.Completion.stems_eq_iff
#print axioms Step19Prep.Completion.stems_inner
#print axioms Step19Prep.Completion.vacuum
#print axioms Step19Prep.Completion.vacuum_inner
#print axioms Step19Prep.Completion.vacuum_mem_domain
#print axioms Step19Prep.Completion.vacuum_ne_zero
#print axioms Step19Prep.Completion.vacuum_norm
#print axioms Step19Prep.Completion.vacuum_word
#print axioms Step19Prep.Completion.word_mem_domain
#print axioms Step19Prep.canonical_unit_of_target_limit
#print axioms Step19Prep.normalized_reconstruction
#print axioms Step19Prep.pairing
#print axioms Step19Prep.reconstructed
#print axioms Step19Prep.target_empty_correlation
#print axioms Step19Prep.target_expectation_unit
