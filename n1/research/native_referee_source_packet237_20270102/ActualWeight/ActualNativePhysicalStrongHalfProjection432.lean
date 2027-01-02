import ActualNativePhysicalStrongJetSeries432
import ActualNativeHalfProjectionBudget432
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
variable {m0:ℕ}[NeZero m0]{I Read:Type}[DecidableEq I]
variable {f:I→NativeSite m0}{s:Read→NativeSite m0}{a:ℝ}
def actualNativePhysicalHalfProjectionJetBudget432(q:ActualNativeJetTriple432)(b c:ℝ≥0∞):ActualNativeJetTriple432:=
  (ActualNativeJetTriple432.one.add (q.mul (2,2*(4*b),2*(4*c+32*b^2)))).scale (1/2:ℂ)

theorem actualNativePhysicalStrongHalfProjection432
    {A E:ActualCountableColorPath I I Read}(u:ActualNativePhysicalPathReach432 A f f s a)(v:ActualNativePhysicalPathReach432 E f f s a)
    (P:ActualNativeCommonPathJetEnvelope432 A)(Q:ActualNativeCommonPathJetEnvelope432 E)(ν:ℝ)
    (q:ActualNativeJetTriple432)(b c:ℝ≥0∞)
    (hu:ActualNativePhysicalStrongJetBudget432 u P ν q)(hv:ActualNativePhysicalStrongJetBudget432 v Q ν (1/4,b,c)):
    ActualNativePhysicalStrongJetBudget432
      (((ActualNativePhysicalPathReach432.one f s a).add
        (u.mul (ActualNativePhysicalPathReach432.series actualOldNativeBandBinomialCoefficient432 v.pow))).scale (1/2:ℂ))
      (actualNativeHalfProjectionEnvelope432 A E P Q) ν (actualNativePhysicalHalfProjectionJetBudget432 q b c):=
  ActualNativePhysicalStrongJetBudget432.scale _ _ _ _
    (ActualNativePhysicalStrongJetBudget432.add _ _ _ _ _ _ _
      (ActualNativePhysicalStrongJetBudget432.one f s a ν)
      (ActualNativePhysicalStrongJetBudget432.mul _ _ _ _ _ _ _ hu
        (ActualNativePhysicalStrongJetBudget432.quarterBinomial v Q ν b c hv))) (1/2:ℂ)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalStrongHalfProjection432
