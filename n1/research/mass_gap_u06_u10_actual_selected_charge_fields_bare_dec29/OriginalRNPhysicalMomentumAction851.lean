import XuGap.ActualCommonRNMomentumRegister
namespace XuGap
noncomputable section
open Filter Topology
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H) (G:Superalgebra S.resolution.smooth)
 (hGen:∀ j,IsTranslationGenerator S j (G.P j))
include hGen in
theorem originalRNPhysicalMomentumAct851 (j:Fin 4):
    (actualRNMomentumRegister S j).act=G.P j:=by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply tendsto_nhds_unique (S.cut_tendsto ((actualRNMomentumRegister S j).act v:H))
  apply (S.cut_tendsto (G.P j v:H)).congr'
  filter_upwards with n
  rw [actualRNMomentumRegister_generator S j n (Nat.cast_nonneg n),
      hGen j n (Nat.cast_nonneg n)]
#print axioms originalRNPhysicalMomentumAct851
end
end XuGap
