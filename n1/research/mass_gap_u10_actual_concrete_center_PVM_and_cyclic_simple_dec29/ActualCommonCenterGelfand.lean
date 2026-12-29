import XuGap.ActualCommonCenterCommCStar
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
 (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
 (hGround:S.cut 0 F.vacuum=F.vacuum)
 (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
set_option synthInstance.maxHeartbeats 10000 in
/-- Literal Gelfand transform of the concrete original common W* algebra,
not an independently postulated commutative spectral space. -/
def actualCommonCenterGelfand :=
  @gelfandStarTransform (actualCommonCenterStarAlgebra F) (actualCommonCenterCommCStar F hDense hGround hTrans)
#print axioms XuGap.actualCommonCenterGelfand
end XuGap
