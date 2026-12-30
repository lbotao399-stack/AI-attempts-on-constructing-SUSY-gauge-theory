import CompactBounds
import CompactProductPSD

/-! Use the constructed actual corrected joint hierarchy as the S' in the
existing compact connected correction receiver. The source input conditions
are the genuine corrected coefficient family regularity and the uniform
localized control for its tempered realization, not an assumed S' equality. -/
set_option autoImplicit false
noncomputable section
open scoped Topology SchwartzMap InnerProductSpace Matrix
open Step18.Canonical Step17Prep.Product Step17Prep.Subset Step17Prep.Exponent Step17Prep.Log
open Step17Prep.Jet Step17Prep.JointDensity YM.Analysis
namespace Step17Prep.JointRealization

abbrev actualCorrectedCoeff (S : Hierarchy) (a0 : ℝ) : Coeff Letter :=
  connectedCorrected a0 (wordEval S)

/-- The actual corrected compact product PSD now uses a *constructed*
canonical continuous joint hierarchy. It is obtained by first realizing
its compact product coefficients and then extending with the genuine
uniform local bound, not by assuming an unrelated S' matches products. -/
theorem constructedCompactConnectedPSD (S : Hierarchy) (axis : Fin 4) (u a0 : ℝ)
    (ha0 : 0<a0) (s : CompactAveragedZTwoStage a0 (wordEval S))
    (hF : ProfileLinear (actualCorrectedCoeff S a0))
    (hB : SourceLocalBounds (actualCorrectedCoeff S a0))
    (hU : UniformCompactControl (actualCorrectedCoeff S a0) hF hB)
    (hpos : NNKernel (halfGram S actualJointTensor targetLabelReflection axis u))
    (hdiag : ∀ p n v w,compactWord (v++w) → v≠[] → w≠[] → DisjointProfiles v w→
      (s.finite p n).delta (v++w)=0)
    (hreflect : ∀ p n w,compactWord w →
      (s.finite p n).delta (reflectList (reflectLetter axis u) w)=star ((s.finite p n).delta w)) :
    NNKernel (fun w v : CompactHalf axis u =>
      halfGram (realizedHierarchy (actualCorrectedCoeff S a0) hF hB hU)
        actualJointTensor targetLabelReflection axis u (toHalf w.val) (toHalf v.val)) :=
  compactConnectedProductPSD S (realizedHierarchy (actualCorrectedCoeff S a0) hF hB hU) axis u a0 ha0 s
    (realized_word_eval (actualCorrectedCoeff S a0) hF hB hU) hpos hdiag hreflect

#print axioms constructedCompactConnectedPSD
end Step17Prep.JointRealization
