import XuGap.ActualPairQuadraticWard
import XuGap.ActualLocalPairFarSource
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

theorem actualPairWard_remote (Q:Module.End ℂ S.resolution.smooth) (s:Bool)
    (hQ:∀ x v,Q (S.translate x v)=S.translate x (Q v))
    {r D:ℝ} (hA:A∈actualLocalVariationalOdd X Q s (closedBall (0:Momentum) r))
    (hB:B∈actualLocalVariationalOdd X Q s (closedBall (0:Momentum) r))
    (d:Spatial) (hd:‖d‖≤D) (b:Bool) (x:Momentum) (y w:Spatial)
    (hsep:6*(r+D)<‖w-y‖):
    Commute (oddDiff Q (S.shiftCore (x+spaceVector y) (actualCenteredPairComponent X A B d b)))
      (S.shiftCore (x+spaceVector w) (actualCenteredPairComponent X A B d b)):=by
  let O:=closedBall (0:Momentum) r
  let V:=O∪translated (spaceVector d) O
  obtain ⟨hR,hI⟩:=actualQuadraticWard_pair X Q s A B hQ hA hB d
  have hC:actualCenteredPairComponent X A B d b∈actualLocalQuadraticWard X Q s V:=by
    cases b <;> assumption
  have h1:=actualQuadraticWard_shift X Q s hQ hC (x+spaceVector y)
  have h2:=actualLocalQuadraticWard_le X Q s (actualQuadraticWard_shift X Q s hQ hC (x+spaceVector w))
  have hBall (z:Momentum):translated z V⊆closedBall z (r+D):=by
    intro t ht
    change t-z∈V at ht
    have h:=actualPairSupport_ball r D d hd ht
    simpa [Metric.mem_closedBall,dist_eq_norm] using h
  have hap:apart (translated (x+spaceVector y) V) (translated (x+spaceVector w) V):=by
    apply apart_mono (equal_time_balls (x:=x+spaceVector y) (y:=x+spaceVector w) (r:=r+D) (s:=r+D) ?_ ?_)
      (hBall _) (hBall _)
    · rfl
    · rw [add_sub_add_left_eq_sub,←map_sub,spaceVector_norm,norm_sub_rev]
      linarith
  exact actualLocalQuadraticWard_remote X Q s hap h1 h2
#print axioms XuGap.actualPairSupport_ball
#print axioms XuGap.actualPairWard_remote
end XuGap
