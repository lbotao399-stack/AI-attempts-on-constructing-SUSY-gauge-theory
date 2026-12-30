import PhysicalDensity
import JointPSD

/-! Consume the unconditional physical ProductDensity theorem in the exact
previous Step17/18 canonical source receivers; no density premise remains. -/
set_option autoImplicit false
noncomputable section
open Step18.Canonical Step17Prep.JointDensity Step17Prep.Product
open Step17Prep.TranslationAverage Step17Prep.Exponent YM.Analysis
namespace Step17Prep.JointDensity.Port

/-- Real common displacement covariance of the same product-hierarchy gives
full arbitrary joint covariance. No density or joint covariance premise. -/
theorem hierarchyTranslation (S : Hierarchy)
    (hP : ∀ (v : Paper.Space) (w : List Letter), wordEval S (w.map (translateLetter v))=wordEval S w) :
    HierarchyTranslationInvariant S := hierarchyTranslation_of_product S productDensity hP

/-- Actual product-word positivity suffices for all jointly smeared strictly
positive halfword tests, with a proved density theorem in this toolchain. -/
theorem jointPSD (S : Hierarchy) (axis : Fin 4) (u : ℝ)
    (hP : NNKernel (ProductKernel S axis u)) :
    NNKernel (halfGram S actualJointTensor targetLabelReflection axis u) :=
  jointPSD_of_product S axis u productDensity hP

/-- Full joint strict-half PSD of the SAME corrected hierarchy follows from
actual finite scalar laws, original canonical PSD and the common limits.
No density, product PSD, or separate arbitrary joint PSD assumption remains. -/
theorem corrected_jointPSD (S S' : Hierarchy) (axis : Fin 4) (u : ℝ) (D : Coeff Letter)
    (hpos : NNKernel (halfGram S actualJointTensor targetLabelReflection axis u))
    (s : TwoStageScalarLimits grade D (wordEval S) (wordEval S'))
    (hdiag : ∀ p n, DiagonalExponent (s.cutoff p n).delta)
    (hreflection : ∀ p n, Reflects (reflectLetter axis u) (s.cutoff p n).delta) :
    NNKernel (halfGram S' actualJointTensor targetLabelReflection axis u) :=
  jointPSD_from_finite_laws S axis u S' D productDensity hpos s hdiag hreflection

#print axioms hierarchyTranslation
#print axioms jointPSD
#print axioms corrected_jointPSD
end Step17Prep.JointDensity.Port
