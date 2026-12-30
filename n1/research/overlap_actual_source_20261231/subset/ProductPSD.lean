import ProductReflectionReindex
import HilbertCore

/-! Consequence of actual product-profile subset correction: positivity on
all finite lists of these tagged product words in the same canonical Gram
completion. No arbitrary-joint-test closure is asserted here. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Product
open Step18.Canonical Step17Prep.Subset YM.Analysis
open scoped InnerProductSpace Matrix

/-- All finite mixed-parity product test families retain positive semidefinite
Gram after the actual signed scalar subset correction. The original source
kernel is the exact full canonical Gram; no independently chosen PSD kernel. -/
theorem actualProductPSD (S S' : Hierarchy) (axis : Fin 4) (u : ℝ)
    (E : List Letter → ℂ)
    (hpos : NNKernel (halfGram S actualJointTensor targetLabelReflection axis u))
    (hconv : ProductScalarConvolution S S' E)
    (evenE : ∀ z, E z ≠ 0 → Even (oddCount grade z))
    (reflectE : ∀ z, E (reflectList (reflectLetter axis u) z) = star (E z))
    (factorE : ∀ w v : Half axis u, ∀ p q : List Letter,
      p.Sublist (reflectList (reflectLetter axis u) w.val) → q.Sublist v.val → E (p++q) = E p * E q) :
    NNKernel (fun w v : Half axis u =>
      halfGram S' actualJointTensor targetLabelReflection axis u (toHalf w) (toHalf v)) := by
  intro m w
  obtain ⟨G⟩ := YM.Kernel.host hpos
  have h := Matrix.posSemidef_gram ℂ (fun i : Fin m => G.stems (canonicalCorrection E (w i)))
  have he : Matrix.gram ℂ (fun i : Fin m => G.stems (canonicalCorrection E (w i))) =
      Matrix.of (fun i j => halfGram S' actualJointTensor targetLabelReflection axis u (toHalf (w i)) (toHalf (w j))) := by
    ext i j
    rw [Matrix.gram_apply,Step19Prep.Completion.stems_inner G]
    exact (actualProductHid S S' axis u E (w i) (w j) hconv evenE reflectE (factorE _ _)).symm
  rw [he] at h
  exact h

#print axioms actualProductPSD
end Step17Prep.Product
