import XuGap.ActualGraphLimitPair
noncomputable section
open Filter Topology Set Metric
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 {D F:ℕ→Module.End ℂ S.resolution.smooth} {A B:Module.End ℂ S.resolution.smooth}
 (hD:ActualGraphConverges S D A) (hF:ActualGraphConverges S F B)
 (hU:ActualUniformSeminormRegular S D) (hV:ActualUniformSeminormRegular S F)
include hD hF hU hV in
theorem actualGraph_centeredPairWard_remote (d:Spatial) (b:Bool) (x:Momentum) (y w:Spatial)
    (Q:Module.End ℂ S.resolution.smooth) (hQ:ActualSeminormRegular S Q)
    (h:∀ᶠ n in atTop,Commute (oddDiff Q (S.shiftCore (x+spaceVector y) (actualCenteredPairComponent X (D n) (F n) d b)))
      (S.shiftCore (x+spaceVector w) (actualCenteredPairComponent X (D n) (F n) d b))):
    Commute (oddDiff Q (S.shiftCore (x+spaceVector y) (actualCenteredPairComponent X A B d b)))
      (S.shiftCore (x+spaceVector w) (actualCenteredPairComponent X A B d b)):=by
  have hC:=actualGraph_centeredPair X hD hF hU hV d b
  have hU':=actualUniform_centeredPair X hU hV d b
  have hY:=ActualGraphConverges.shift S hC (x+spaceVector y)
  have hW:=ActualGraphConverges.shift S hC (x+spaceVector w)
  have hUY:=ActualUniformSeminormRegular.shift S hU' (fun _:ℕ=>x+spaceVector y)
  have hUW:=ActualUniformSeminormRegular.shift S hU' (fun _:ℕ=>x+spaceVector w)
  have hQᵤ:=ActualUniformSeminormRegular.constant (α:=ℕ) S Q hQ
  have hQU:=ActualUniformSeminormRegular.sub S (ActualUniformSeminormRegular.mul S hQᵤ hUY) (ActualUniformSeminormRegular.mul S hUY hQᵤ)
  exact (ActualGraphConverges.gradedComm S (ActualGraphConverges.oddDiff S hY hUY Q hQ) hW hQU hUW 1
    (h.mono fun n hn=>by simpa only [one_smul] using hn.eq)).trans (one_smul _ _)
omit [CompleteSpace H] in
include hD hF hU hV in
theorem actualGraph_spatialPair_vanish (x y:Spatial)
    (h:∀ᶠ n in atTop,actualSpatialPair (S:=S) (D n) (F n) x y=0):
    actualSpatialPair (S:=S) A B x y=0:=
  ActualGraphConverges.eventualEq S (actualGraph_spatialPair hD hF hU hV x y)
    (ActualGraphConverges.constant S 0) h
include hD hF hU hV in
theorem actualGraph_centeredPairFar (d:Spatial) (b:Bool) (x:Momentum)
    (W:Module.End ℂ S.resolution.smooth) (hW:ActualSeminormRegular S W)
    (h:∀ᶠ k:ℕ in atTop,∀ᶠ n:ℕ in atTop,
      Commute (S.shiftCore (spaceRay k+x) (actualCenteredPairComponent X (D n) (F n) d b)) W):
    ∀ᶠ k:ℕ in atTop,Commute (S.shiftCore (spaceRay k+x) (actualCenteredPairComponent X A B d b)) W:=by
  filter_upwards [h] with k hk
  have hC:=actualGraph_centeredPair X hD hF hU hV d b
  have hU':=actualUniform_centeredPair X hU hV d b
  have hY:=ActualGraphConverges.shift S hC (spaceRay k+x)
  have hUY:=ActualUniformSeminormRegular.shift S hU' (fun _:ℕ=>spaceRay k+x)
  exact (ActualGraphConverges.gradedComm S hY (ActualGraphConverges.constant S W) hUY
    (ActualUniformSeminormRegular.constant S W hW) 1 (hk.mono fun n hn=>by simpa only [one_smul] using hn.eq)).trans (one_smul _ _)
#print axioms XuGap.actualGraph_centeredPairWard_remote
#print axioms XuGap.actualGraph_spatialPair_vanish
#print axioms XuGap.actualGraph_centeredPairFar
end XuGap
