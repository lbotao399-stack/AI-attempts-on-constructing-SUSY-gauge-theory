import BoxKernel
import BlockFubini
import ProductAgreement
import PhysicalMultilinear
import PhysicalLocal
import CommonBox
import CompactRealization
import HierarchyRealization
import CompactBounds
import CorrectedConsumer
import FullCorrectionReceiver

#print axioms Step17Prep.JointRealization.origin
#print axioms Step17Prep.JointRealization.margin
#print axioms Step17Prep.JointRealization.middleCube
#print axioms Step17Prep.JointRealization.middle_closed
#print axioms Step17Prep.JointRealization.middle_in_open
#print axioms Step17Prep.JointRealization.middle_in_closed
#print axioms Step17Prep.JointRealization.middle_compact
#print axioms Step17Prep.JointRealization.BoxTest
#print axioms Step17Prep.JointRealization.box_compact
#print axioms Step17Prep.JointRealization.jetMax
#print axioms Step17Prep.JointRealization.jetMax_deriv
#print axioms Step17Prep.JointRealization.BoxProductBound
#print axioms Step17Prep.JointRealization.blockMode
#print axioms Step17Prep.JointRealization.mode_jet_growth
#print axioms Step17Prep.JointRealization.mode_source_growth
#print axioms Step17Prep.JointRealization.kernelTerm
#print axioms Step17Prep.JointRealization.box_coeff_bound
#print axioms Step17Prep.JointRealization.kernelTerm_bound
#print axioms Step17Prep.JointRealization.kernelTerm_summable
#print axioms Step17Prep.JointRealization.boxKernel
#print axioms Step17Prep.JointRealization.boxKernel_bound
#print axioms Step17Prep.JointRealization.blockEquiv
#print axioms Step17Prep.JointRealization.blockEquiv_apply
#print axioms Step17Prep.JointRealization.blockMeasurable
#print axioms Step17Prep.JointRealization.block_measurePreserving
#print axioms Step17Prep.JointRealization.block_phase
#print axioms Step17Prep.JointRealization.cubeCoeff_product
#print axioms Step17Prep.JointRealization.jetMax_continuous
#print axioms Step17Prep.JointRealization.partial_support
#print axioms Step17Prep.JointRealization.box_product_tendsto
#print axioms Step17Prep.JointRealization.rectangle
#print axioms Step17Prep.JointRealization.mem_rectangle
#print axioms Step17Prep.JointRealization.rectangle_tendsto
#print axioms Step17Prep.JointRealization.rectangular_partial
#print axioms Step17Prep.JointRealization.boxKernel_product
#print axioms Step17Prep.JointRealization.ofFn_update_slot
#print axioms Step17Prep.JointRealization.labelList
#print axioms Step17Prep.JointRealization.labelList_update
#print axioms Step17Prep.JointRealization.physicalMulti
#print axioms Step17Prep.JointRealization.pointWordCLE
#print axioms Step17Prep.JointRealization.liftFlat
#print axioms Step17Prep.JointRealization.liftFlat_apply
#print axioms Step17Prep.JointRealization.flatMulti
#print axioms Step17Prep.JointRealization.flatMulti_apply
#print axioms Step17Prep.JointRealization.physicalOuter
#print axioms Step17Prep.JointRealization.physicalOuter_compact
#print axioms Step17Prep.JointRealization.liftFlat_support
#print axioms Step17Prep.JointRealization.liftFlat_jet
#print axioms Step17Prep.JointRealization.flatMulti_bound
#print axioms Step17Prep.JointRealization.SourceLocalBounds
#print axioms Step17Prep.JointRealization.pointBox
#print axioms Step17Prep.JointRealization.pointOpen
#print axioms Step17Prep.JointRealization.pointBox_closed
#print axioms Step17Prep.JointRealization.pointOpen_open
#print axioms Step17Prep.JointRealization.pointOpen_subset
#print axioms Step17Prep.JointRealization.flattenTest
#print axioms Step17Prep.JointRealization.PhysicalBox
#print axioms Step17Prep.JointRealization.in_physicalBox
#print axioms Step17Prep.JointRealization.exists_strict_scale
#print axioms Step17Prep.JointRealization.LocalData
#print axioms Step17Prep.JointRealization.chooseLocalData
#print axioms Step17Prep.JointRealization.flattenInto
#print axioms Step17Prep.JointRealization.physicalKernel
#print axioms Step17Prep.JointRealization.flattenFactor
#print axioms Step17Prep.JointRealization.factor_in_box
#print axioms Step17Prep.JointRealization.liftFlat_flattenFactor
#print axioms Step17Prep.JointRealization.physicalKernel_product
#print axioms Step17Prep.JointRealization.physicalKernel_continuous
#print axioms Step17Prep.JointRealization.exists_open_cutoff
#print axioms Step17Prep.JointRealization.CommonProducts
#print axioms Step17Prep.JointRealization.common_span_closure
#print axioms Step17Prep.JointRealization.common_product_box
#print axioms Step17Prep.JointRealization.physicalKernel_compatible
#print axioms Step17Prep.JointRealization.compact_set_scale
#print axioms Step17Prep.JointRealization.localRead
#print axioms Step17Prep.JointRealization.compactValue
#print axioms Step17Prep.JointRealization.compactValue_local
#print axioms Step17Prep.JointRealization.compactKernelPos
#print axioms Step17Prep.JointRealization.compactKernelZero
#print axioms Step17Prep.JointRealization.compactKernel
#print axioms Step17Prep.JointRealization.compactKernel_pos
#print axioms Step17Prep.JointRealization.compactKernel_zero
#print axioms Step17Prep.JointRealization.compact_factors_scale
#print axioms Step17Prep.JointRealization.compactKernel_product
#print axioms Step17Prep.JointRealization.unliftOne
#print axioms Step17Prep.JointRealization.lift_unlift
#print axioms Step17Prep.JointRealization.unlift_compact
#print axioms Step17Prep.JointRealization.lift_compact
#print axioms Step17Prep.JointRealization.factors
#print axioms Step17Prep.JointRealization.productList_factors
#print axioms Step17Prep.JointRealization.nth_mem_word
#print axioms Step17Prep.JointRealization.factors_compact
#print axioms Step17Prep.JointRealization.actual_profile_product
#print axioms Step17Prep.JointRealization.compact_profile
#print axioms Step17Prep.JointRealization.compactKernel_word
#print axioms Step17Prep.JointRealization.UniformCompactControl
#print axioms Step17Prep.JointRealization.realizedData
#print axioms Step17Prep.JointRealization.realizedHierarchy
#print axioms Step17Prep.JointRealization.realized_word_eval
#print axioms Step17Prep.JointRealization.hierarchy_unique
#print axioms Step17Prep.JointRealization.realizedHierarchy_unique
#print axioms Step17Prep.JointRealization.jointJet
#print axioms Step17Prep.JointRealization.jointJet_deriv
#print axioms Step17Prep.JointRealization.flattenTest_jet
#print axioms Step17Prep.JointRealization.compactKernel_localBound
#print axioms Step17Prep.JointRealization.actualCorrectedCoeff
#print axioms Step17Prep.JointRealization.constructedCompactConnectedPSD
#print axioms Step17Prep.JointRealization.cutoffLetter
#print axioms Step17Prep.JointRealization.cutoffProduct
#print axioms Step17Prep.JointRealization.cutoffProfile
#print axioms Step17Prep.JointRealization.cutoffProduct_word
#print axioms Step17Prep.JointRealization.cutoffProfile_tendsto
#print axioms Step17Prep.JointRealization.productPSD_of_compact
#print axioms Step17Prep.JointRealization.fullPSD_of_compact_products
#print axioms Step17Prep.JointRealization.constructedConnectedJointPSD
#print axioms Step17Prep.JointRealization.hierarchyTranslation_compact
