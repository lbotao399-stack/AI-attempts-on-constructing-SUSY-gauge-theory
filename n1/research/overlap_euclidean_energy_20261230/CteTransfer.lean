import CteAnalytic
import EuhMatch

/-!
# The transported heat family reads the spectral calculus at every nonnegative time
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open scoped NNReal
open OsReflection HeatCurve EuclideanEnergy
namespace CommonTime
variable {T : Theory}

theorem transfer : TransferClaim := by
  intro T H _ _ _ P U p J tr
  have c := continuation (T := T) p J tr
  have z : transported (T := T) P J 0 = ContinuousLinearMap.id ℂ T.H := by
    apply ContinuousLinearMap.ext
    intro v
    change J (P (0 : ℝ).toNNReal (J.symm v)) = v
    simp [p.heat.zero]
  obtain ⟨B,e⟩ := EuclideanHeat.formula c z
  refine ⟨c, (EuclideanEnergy.spectrum c).2, B, e, ?_⟩
  intro t v
  rw [← e t t.property]
  change J (P t v) = J (P (t : ℝ).toNNReal (J.symm (J v)))
  rw [J.symm_apply_apply,Real.toNNReal_coe]

#print axioms CommonTime.transfer
end CommonTime
