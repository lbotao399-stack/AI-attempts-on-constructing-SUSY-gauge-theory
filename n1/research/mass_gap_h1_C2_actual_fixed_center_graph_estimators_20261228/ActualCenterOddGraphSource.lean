import XuGap.ActualGraphLimitPairLocal
import XuGap.ActualCenterOddBoostUniformPowers
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (P:PointForm S.resolution.pieces) (b:ContDiffBump (0:ℝ))
 {D F:ℕ→Module.End ℂ S.resolution.smooth} {A B:Module.End ℂ S.resolution.smooth}
 (hD:ActualGraphConverges S D A) (hF:ActualGraphConverges S F B)
 (hU:ActualUniformSeminormRegular S D) (hV:ActualUniformSeminormRegular S F)
 (r:ℝ)
 (hRead:∀ y:Spatial,∀ u v:S.resolution.smooth,
    ⟪(u:H),(actualSpatialOdd S A y v:H)⟫_ℂ=
      ∫ t:ℝ,(b.normed volume t:ℂ)*P.read (t • axis 0+spaceVector y) u v)
 (hAdj:∀ᶠ n in atTop,∀ u v:S.resolution.smooth,⟪(D n u:H),(v:H)⟫_ℂ=⟪(u:H),(F n v:H)⟫_ℂ)
 (hQ:∀ z:ℂ,ActualSeminormRegular S (X.fields.susy.spin z))
 (hW:∀ W:CoreField S.resolution.smooth,W∈X.fields.fields univ→ActualSeminormRegular S W.act)
 (hLocal:∀ d:Spatial,‖d‖≤6*r→∀ c:Bool,∀ z:ℂ,∀ x:Momentum,∀ y w:Spatial,
    6*(r+6*r)<‖w-y‖→∀ᶠ n in atTop,
    Commute (oddDiff (X.fields.susy.spin z) (S.shiftCore (x+spaceVector y) (actualCenteredPairComponent X (D n) (F n) d c)))
      (S.shiftCore (x+spaceVector w) (actualCenteredPairComponent X (D n) (F n) d c))∧
    Commute (oddDiff ((X.fields.susy.spin z)*(X.fields.susy.spin z)) (S.shiftCore (x+spaceVector y) (actualCenteredPairComponent X (D n) (F n) d c)))
      (S.shiftCore (x+spaceVector w) (actualCenteredPairComponent X (D n) (F n) d c)))
 (hFar:∀ d:Spatial,‖d‖≤6*r→∀ c:Bool,∀ W:CoreField S.resolution.smooth,W∈X.fields.fields univ→∀ x:Momentum,
    ∀ᶠ k:ℕ in atTop,∀ᶠ n:ℕ in atTop,Commute (S.shiftCore (spaceRay k+x) (actualCenteredPairComponent X (D n) (F n) d c)) W.act)
 (hSpatial:∀ x y:Spatial,6*r<‖y-x‖→∀ᶠ n in atTop,actualSpatialPair (S:=S) (D n) (F n) x y=0)
def actualCenterOddTimeSource_of_graph:
    ActualCenterOddTimeSource X P b where
  A:=A
  B:=B
  r:=r
  hRead:=hRead
  hAdj:=ActualGraphConverges.formalAdjoint S hD hF hAdj
  hA:=ActualGraphConverges.regular S hD hU
  hB:=ActualGraphConverges.regular S hF hV
  hLocal:=fun d hd c z x y w hs=>by
    have h:=hLocal d hd c z x y w hs
    exact ⟨actualGraph_centeredPairWard_remote X hD hF hU hV d c x y w _ (hQ z) (h.mono fun _ hn=>hn.1),
      actualGraph_centeredPairWard_remote X hD hF hU hV d c x y w _
        (ActualSeminormRegular.mul S (hQ z) (hQ z)) (h.mono fun _ hn=>hn.2)⟩
  hFar:=fun d hd c W hW' x=>actualGraph_centeredPairFar X hD hF hU hV d c x W.act (hW W hW') (hFar d hd c W hW' x)
  hSpatial:=fun x y hs=>actualGraph_spatialPair_vanish hD hF hU hV x y (hSpatial x y hs)
#print axioms XuGap.actualCenterOddTimeSource_of_graph
end XuGap
