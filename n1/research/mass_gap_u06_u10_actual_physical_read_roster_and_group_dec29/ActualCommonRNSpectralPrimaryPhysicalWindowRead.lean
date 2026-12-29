import XuGap.ActualCommonRNSpectralPrimaryPhysicalApprox
import XuGap.ActualWindowWave
noncomputable section
open Set Filter MeasureTheory Topology
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H)
theorem actualWindowWave_asRead851 (e:ℝ) (j:ℕ) (x:Momentum):
    actualWindowWave S e j x=
      S.read (fun p=>translationWave (splitPosition (e⁻¹•x)) p*actualEnergyWindowSymbol e j p):=by
  unfold actualWindowWave actualEnergyWindow
  change S.read (translationWave (splitPosition (e⁻¹•x)))*S.read (actualEnergyWindowSymbol e j)=_
  exact (S.mul (translationWave_bounded _) (actualEnergyWindowSymbol_bounded _ _)).symm

theorem actualWindowWaveSymbol_bounded851 (e:ℝ) (j:ℕ) (x:Momentum):
    BoundedSymbol (fun p=>translationWave (splitPosition (e⁻¹•x)) p*actualEnergyWindowSymbol e j p):=
  (translationWave_bounded _).product (actualEnergyWindowSymbol_bounded _ _)

#print axioms actualWindowWave_asRead851
#print axioms actualWindowWaveSymbol_bounded851
end XuGap.NativeSchwartz
