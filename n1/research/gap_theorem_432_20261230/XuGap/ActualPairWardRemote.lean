import XuGap.ActualPairRealImag
import XuGap.ApartRegions

noncomputable section

open Set Metric

namespace XuGap

variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (A B:Module.End ℂ S.resolution.smooth)

def actualCenteredPairComponent (d:Spatial) (b:Bool):Module.End ℂ S.resolution.smooth:=
  if b then actualCenteredCore X (actualPairImag (S:=S) A B d)
  else actualCenteredCore X (actualPairReal (S:=S) A B d)

theorem actualPairSupport_ball (r D:ℝ) (d:Spatial) (hd:‖d‖≤D):
    closedBall (0:Momentum) r∪translated (spaceVector d) (closedBall 0 r)⊆closedBall 0 (r+D):=by
  intro y hy
  rw [Metric.mem_closedBall,dist_zero_right]
  rcases hy with hy|hy
  · rw [Metric.mem_closedBall,dist_zero_right] at hy
    linarith [norm_nonneg d]
  · change y-spaceVector d∈closedBall (0:Momentum) r at hy
    rw [Metric.mem_closedBall,dist_zero_right] at hy
    calc
      _ = ‖y-spaceVector d+spaceVector d‖:=by rw [sub_add_cancel]
      _ ≤ _ :=(norm_add_le _ _).trans (add_le_add hy ((spaceVector_norm d).trans_le hd))

end XuGap
