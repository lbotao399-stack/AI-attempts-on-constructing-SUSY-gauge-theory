import XuGap.ActualGroundCornerDirectAbelian
import XuGap.ActualCommonGraphAbelian
noncomputable section
open Set Filter Topology
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (hStrong:∀ v:H,Tendsto (fun n=>actualFarMeanLiteral S n v) atTop (𝓝 (S.cut 0 v)))

include hDense hGround hTrans hStrong in
theorem actualCommonGraph_farDirectAbelian (X Y:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X)
    (hY:GraphComm S.resolution.dense (F.fields univ) Y):Commute X Y:=by
  have hAtom:∀ y:Momentum,∀ A:F.fields univ,∃ B:F.fields univ,∀ v:S.resolution.smooth,
      S.translate y (A.val.act v)=B.val.act (S.translate y v):=by
    intro y A
    obtain ⟨a,ha⟩:=actualGroundAtom_field_surjective F A
    refine ⟨(a.shift y).field,?_⟩
    intro u
    rw [←ha]
    exact hTrans a.i a.f a.compact y u
  exact actualCommonGraph_abelian (actualGroundCorner_directComm F hTrans hStrong) hDense hGround hAtom X Y hX hY

#print axioms XuGap.actualCommonGraph_farDirectAbelian
end XuGap
