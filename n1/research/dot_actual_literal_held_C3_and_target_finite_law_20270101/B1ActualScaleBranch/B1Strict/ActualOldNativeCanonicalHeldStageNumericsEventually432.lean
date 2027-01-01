import ActualOldNativeCanonicalSectorLiteralScale432
import ActualOldNativeCanonicalSectorScalarThreshold432
import ActualOldNativeAllChannelCanonicalCovarianceFromSector432

/-! Actual stage numerical admission under the original positive
lower macro radius comparability, with fixed hLarge threshold the
same exact original physical weighted Gram constants. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851
open Filter Topology
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}
theorem actualOldNativeCanonicalHeldStageNumericsEventually432
    (row:ActualOrdinaryRowConstants)(P J:ℕ)(κmin ε δF δQ lam ρ:ℝ)
    (hε:0<ε)(hcd:0<row.cdfine)(hκ:0<step.κ)(hL2:2≤step.L)
    (hF:0<δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)(hQ:0<δQ)(hδQ:δQ≤1)
    (hρ:0<ρ)(r:ℝ→ℝ)(c:ℝ)(hc:0<c)
    (hr:∀ᶠ x in 𝓝[>] (0:ℝ),c*(Real.log (x^(-2:ℝ)))^2≤r x):
    let A0:=Classical.choose (actualOldNativeCanonicalSectorScalarThreshold432 (step:=step) (I:=I)
      row P (actualOldNativeCanonicalSectorStageD432 step.L P) (actualOldNativeCanonicalSectorStageK432 step.L P)
      ε δF δQ hε hcd hκ hL2 hF hFs hQ hδQ)
    let rGeom:=Classical.choose (actualOldNativeCanonicalSectorStageGeometry432 step.L P step.hL).2.2.2.2
    let rLarge:=
      let BQ:=3*(5*((step.L+8*P:ℕ):ℝ)+ε)
      let E:=(3*(Fintype.card HistTwo:ℝ)*actualOldHistUniformEllCap432 J κmin row)*
        actualOldNativeLiftGeom432 (actualOldHistUniformContourWidth432 J κmin row/4)*Real.exp lam
      let RF:=(4:ℝ)/(step.L:ℝ)+2
      let RQ:=((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2
      let F0:=12*Real.exp (lam*RF)
      let N0:=3*BQ*Real.exp (lam*RQ)
      let Kmat:=Real.sqrt (1/384:ℝ)*(Real.sqrt row.cdfine*F0+E*F0+Real.sqrt step.κ*N0)
      let B:=Kmat*(384*(36*(step.L:ℝ)^4+12))*nativeShellConstant (lam-ρ)
      let m:=actualOldNativeUniformFloorLambda432 step.L (5*step.L+12*P) row.cdfine step.κ
      let Bw:ℝ:=B^2+1
      let hm:0<m:=(actualOldNativeSelectedFloorUniformConstants432 step.L (5*step.L+12*P) row.cdfine step.κ hcd hκ).1
      let hm1:m≤1:=(actualOldNativeSelectedFloorUniformConstants432 step.L (5*step.L+12*P) row.cdfine step.κ hcd hκ).2.1
      let hB:0≤Bw:=by dsimp [Bw];positivity
      Classical.choose (actualOldNativeCanonicalCovarianceLargeWindowRadius432 step.L m ρ Bw hm hm1 hρ hB)
    ∀ᶠ x in 𝓝[>] (0:ℝ),0≤x^((49:ℝ)/50)∧x^((49:ℝ)/50)<A0∧rGeom≤r x∧rLarge≤r x:=by
  intro A0 rGeom rLarge
  have hA0:0<A0:=(Classical.choose_spec (actualOldNativeCanonicalSectorScalarThreshold432 (step:=step) (I:=I)
      row P (actualOldNativeCanonicalSectorStageD432 step.L P) (actualOldNativeCanonicalSectorStageK432 step.L P)
      ε δF δQ hε hcd hκ hL2 hF hFs hQ hδQ)).1
  exact actualOldNativeCanonicalSectorLiteralScale432 A0 rGeom rLarge c hA0 hc r hr
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalHeldStageNumericsEventually432
