import XuGap.ActualSpectralPowerCore
import XuGap.FourGenerators
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)
theorem actualEnergyTranslationGenerator :
    IsTranslationGenerator T 0 (actualEnergyGenerator T) := by
  intro e he x
  rw [actualEnergyGenerator_cut T e x]
  apply congrArg (fun A : H →L[ℂ] H => A x)
  apply T.congr (firstMoment_bounded _) (momentum_bounded _ _)
  intro p hp
  have ht : 0 ≤ p.1 := (norm_nonneg _).trans hp
  by_cases h : p.1 ≤ e <;> simp [momentumSymbol,firstMoment,h,hp,component_zero,max_eq_left ht]

theorem actualEnergyTranslationDerivative (x : T.resolution.smooth) :
    HasDerivAt (fun t : ℝ => T.U (t • coordinateAxis 0) x)
      (Complex.I • (actualEnergyGenerator T x:H)) 0 :=
  (actualEnergyTranslationGenerator T).derivative x

#print axioms XuGap.actualEnergyTranslationGenerator
#print axioms XuGap.actualEnergyTranslationDerivative
end XuGap
