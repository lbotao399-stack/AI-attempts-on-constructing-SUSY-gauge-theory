import LocalFromUniform

/-! The same concrete corrected hierarchy, now with all source regularity
derived from the old continuous hierarchy and its genuine original
uniform translated-box product bound. Finite physical reflection laws,
old PSD and common source limits remain explicit. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology SchwartzMap BigOperators
open Step18.Canonical Step17Prep.Product Step17Prep.Subset Step17Prep.Exponent
open Step17Prep.Log Step17Prep.Jet Step17Prep.TranslationAverage
open Step17Prep.JointDensity Step17Prep.JointRealization Step17Prep.JointUniform
namespace Step17Prep.CorrectedUniform

theorem actualCorrectedLocalBounds (S : Hierarchy) (a0 : ℝ) (ha0 : 0<a0)
    (h : UniformTranslatedProductBound (wordEval S)) :
    SourceLocalBounds (actualCorrectedCoeff S a0) :=
  sourceLocalBounds_from_uniform (actualCorrected_profileLinear S a0)
    (correctedHierarchyUniformBound S a0 ha0 h)

/-- Actual corrected continuous canonical hierarchy, no supplied S'
or independent multilinearity/local/global bounds of corrected F. -/
def actualCorrectedHierarchy (S : Hierarchy) (a0 : ℝ) (ha0 : 0<a0)
    (h : UniformTranslatedProductBound (wordEval S)) : Hierarchy :=
  uniformHierarchy _ (actualCorrected_profileLinear S a0)
    (actualCorrectedLocalBounds S a0 ha0 h) (correctedHierarchyUniformBound S a0 ha0 h)

theorem actualCorrectedHierarchy_word (S : Hierarchy) (a0 : ℝ) (ha0 : 0<a0)
    (h : UniformTranslatedProductBound (wordEval S)) (w : List Letter) (hw : compactWord w) :
    wordEval (actualCorrectedHierarchy S a0 ha0 h) w=actualCorrectedCoeff S a0 w :=
  uniformHierarchy_word _ _ _ _ w hw

theorem actualCorrectedHierarchy_vacuum (S : Hierarchy) (a0 : ℝ) (ha0 : 0<a0)
    (h : UniformTranslatedProductBound (wordEval S)) :
    actualCorrectedHierarchy S a0 ha0 h 0 Fin.elim0 emptyTest=S 0 Fin.elim0 emptyTest := by
  change wordEval (actualCorrectedHierarchy S a0 ha0 h) []=wordEval S []
  rw [actualCorrectedHierarchy_word S a0 ha0 h [] compactWord_nil]
  change conv grade (actualExp grade (connectedCellDelta a0 (wordEval S))) (wordEval S) []=_
  simp [conv,correctedValue,splits,actualExp_unit]

theorem actualCorrectedHierarchy_unique (S T : Hierarchy) (a0 : ℝ) (ha0 : 0<a0)
    (h : UniformTranslatedProductBound (wordEval S))
    (hT : ∀ w,compactWord w→wordEval T w=actualCorrectedCoeff S a0 w) :
    T=actualCorrectedHierarchy S a0 ha0 h :=
  hierarchy_unique T _ (fun w hw=>(hT w hw).trans (actualCorrectedHierarchy_word S a0 ha0 h w hw).symm)

/-- Full arbitrary joint strict-half word Gram positivity of the realized
corrected source. Source regularity assumptions now concern only the
original uniform product bound, not any separately postulated corrected
hierarchy or corrected local/temperedness/linearity estimates. -/
theorem actualCorrectedHierarchy_PSD (S : Hierarchy) (axis : Fin 4) (u a0 : ℝ)
    (ha0 : 0<a0) (s : CompactAveragedZTwoStage a0 (wordEval S))
    (h : UniformTranslatedProductBound (wordEval S))
    (hpos : YM.Analysis.NNKernel (halfGram S actualJointTensor targetLabelReflection axis u))
    (hdiag : ∀ p n v w,compactWord (v++w)→v≠[]→w≠[]→DisjointProfiles v w→
      (s.finite p n).delta (v++w)=0)
    (hreflect : ∀ p n w,compactWord w→
      (s.finite p n).delta (reflectList (reflectLetter axis u) w)=star ((s.finite p n).delta w)) :
    YM.Analysis.NNKernel (halfGram (actualCorrectedHierarchy S a0 ha0 h)
      actualJointTensor targetLabelReflection axis u) :=
  correctedJointPSD_of_oldUniform S axis u a0 ha0 s h (actualCorrected_profileLinear S a0)
    (actualCorrectedLocalBounds S a0 ha0 h) hpos hdiag hreflect

/-- Existing joint translation transfer for the same actual constructed
hierarchy. The compact-product covariance input is the physical corrected
coefficient identity, not a postulated true joint covariance. -/
theorem actualCorrectedHierarchy_translation (S : Hierarchy) (a0 : ℝ) (ha0 : 0<a0)
    (h : UniformTranslatedProductBound (wordEval S))
    (hc : ∀ (v : Paper.Space) (w : List Letter),compactWord w→
      actualCorrectedCoeff S a0 (w.map (translateLetter v))=actualCorrectedCoeff S a0 w) :
    HierarchyTranslationInvariant (actualCorrectedHierarchy S a0 ha0 h) := by
  apply hierarchyTranslation_compact
  intro v w hw
  rw [actualCorrectedHierarchy_word _ _ _ _ _ ((compactWord_translate v w).mpr hw),
    actualCorrectedHierarchy_word _ _ _ _ _ hw]
  exact hc v w hw

end Step17Prep.CorrectedUniform
