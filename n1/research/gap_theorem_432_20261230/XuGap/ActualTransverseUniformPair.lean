import XuGap.ActualTransverseCrop
import XuGap.PhysicalBand
import XuGap.RecoverCentered

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap InnerProductSpace

namespace XuGap

variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 {E:ℝ} (he:0<E)

variable {D:Type*} [AddCommGroup D] [Module ℂ D] {EP:EnergyPieces D H}
  {T:VacuumTranslations H}

omit [CompleteSpace H] in
theorem actualCrop_moving_zero (a b c d:ℝ) (Z:H→L[ℂ] H):
    S.moving (S.read (actualTransverseCropSymbol E he.le a b c d)*Z*S.read (actualTransverseCropSymbol E he.le a b c d)) E 1 0=
      S.read (actualTransverseCropSymbol E he.le a b c d)*Z*S.read (actualTransverseCropSymbol E he.le a b c d):=by
  rw [JointSpectrum.moving,smul_zero,S.transport_zero]
  unfold compressed
  let P:=S.read (actualTransverseCropSymbol E he.le a b c d)
  change S.cut E*(P*Z*P)*S.cut E=P*Z*P
  have h:S.cut E*P=P:=actualTransverseCrop_inside S E he.le a b c d
  have h':P*S.cut E=P:=by
    exact (S.cut_comm (actualTransverseCrop_bounded E he.le a b c d) E).eq.trans h
  calc
    _ = (S.cut E*P)*Z*(P*S.cut E):=by noncomm_ring
    _ = _ :=by rw [h,h']

end XuGap
