import HcvUniform
import PwrEnd

/-!
# Complex differentiability of the time orbit on the range of the transfer operator
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open scoped NNReal ComplexOrder
open OsReflection HeatPower EuclideanEnergy Complex
namespace HeatCurve
variable {T : Theory}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : ℝ≥0 → H →L[ℂ] H} {U : ℝ → H ≃ₗᵢ[ℂ] H}

theorem regularized (b : Heat P) (g : TimeEvolution P U) (w v : H) :
    DifferentiableOn ℂ (fun z : ℂ => ⟪w,P z.im.toNNReal (U z.re (P 1 v))⟫_ℂ)
      {z | 0 < z.im} := by
  let r : C(spectrum ℂ (P 1),ℂ) := ⟨Subtype.val,continuous_subtype_val⟩
  have a : IsStarNormal (P 1) := (time_sa b _).isStarNormal
  let l : C(spectrum ℂ (P 1),ℂ) →L[ℂ] ℂ := (innerSL ℂ w).comp
    ((ContinuousLinearMap.apply ℂ H v).comp (cfcL (R := ℂ) a))
  apply (l.differentiable.comp_differentiableOn (analytic r)).congr
  intro z hz
  have h : 0 < z.im.toNNReal := Real.toNNReal_pos.mpr hz
  rw [OsReflection.merge b g _ h (power b _ h)]
  change ⟪w,cfc (phase z) (P 1) v⟫_ℂ = _
  rw [cfc_eq_cfcL a (phase_cont z).continuousOn]
  rfl

#print axioms HeatCurve.regularized
end HeatCurve
