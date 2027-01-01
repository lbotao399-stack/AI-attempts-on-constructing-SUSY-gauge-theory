import WardSectorJets
import TargetContactJets.Coefficients

/-! Use the old algebraic integral extension once for both components. It commutes with conjugation without any sector symmetry. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
open scoped ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
def lift (L : (Ω → ℝ) →ₗ[ℝ] ℝ) : (Ω → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ⟨L (fun x => (f x).re), L (fun x => (f x).im)⟩
  map_add' := by
    intro f g
    apply Complex.ext
    · exact map_add L (fun x => (f x).re) (fun x => (g x).re)
    · exact map_add L (fun x => (f x).im) (fun x => (g x).im)
  map_smul' := by
    intro z f
    apply Complex.ext
    · change L (z.re • (fun x => (f x).re) - z.im • (fun x => (f x).im)) =
        z.re * L (fun x => (f x).re) - z.im * L (fun x => (f x).im)
      rw [map_sub,map_smul,map_smul]; rfl
    · change L (z.re • (fun x => (f x).im) + z.im • (fun x => (f x).re)) =
        z.re * L (fun x => (f x).im) + z.im * L (fun x => (f x).re)
      rw [map_add,map_smul,map_smul]; rfl

def Evaluates (μ : Measure Ω) (E : (Ω → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  (∀ f, Integrable f μ → E f = ∫ x, f x ∂μ) ∧
  (∀ f : Ω → ℂ, E (fun x => conj (f x)) = conj (E f))

theorem extension (μ : Measure Ω) : ∃ E, Evaluates μ E := by
  obtain ⟨L,h⟩ := WardSectorJets.extend_integral μ
  refine ⟨lift L,?_,?_⟩
  · intro f hf
    exact Complex.ext ((h _ hf.re).trans (integral_re hf)) ((h _ hf.im).trans (integral_im hf))
  · intro f
    exact Complex.ext rfl (map_neg L (fun x => (f x).im))

theorem ae_value [IsProbabilityMeasure μ] {E : (Ω → ℂ) →ₗ[ℂ] ℂ}
    (h : Evaluates μ E) {f : Ω → ℂ} {c : ℂ} (v : ∀ᵐ x ∂μ, f x = c) : E f = c := by
  have w : f =ᵐ[μ] fun _ => c := v
  rw [h.1 f ((integrable_const c).congr w.symm),integral_congr_ae w]
  simp

end
end TargetContactJets

#print axioms TargetContactJets.lift
#print axioms TargetContactJets.Evaluates
#print axioms TargetContactJets.extension
#print axioms TargetContactJets.ae_value
