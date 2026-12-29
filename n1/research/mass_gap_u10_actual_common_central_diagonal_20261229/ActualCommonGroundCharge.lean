import XuGap.ActualCommonCentralGrade
import XuGap.ChargeSpectrum
noncomputable section
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}

/-- Every vector in the actual common ground cut is annihilated by
both original supercharges, not just the selected vacuum. -/
theorem actualCommonGround_charge (hEnergy:EnergyCut (F.susy.P 0) S.cut)
    (v:S.resolution.smooth) (hv:S.cut 0 v=v) (i:Fin 2):
    F.susy.Q i v=0 ∧ F.susy.bar i v=0:=by
  apply F.susy.vacuum
  apply norm_eq_zero.mp
  exact le_antisymm ((hEnergy.low 0 le_rfl v hv).trans (by simp)) (norm_nonneg _)

#print axioms XuGap.actualCommonGround_charge
end XuGap
