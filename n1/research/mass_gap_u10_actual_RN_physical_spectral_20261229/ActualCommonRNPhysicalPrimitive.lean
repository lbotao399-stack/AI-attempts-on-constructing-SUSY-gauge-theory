import XuGap.ActualCommonRNPrimitiveFamily
import XuGap.ActualCommonGraphCutCharges
import XuGap.ActualDiagonalPointBandCentral
noncomputable section
open Set MeasureTheory
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

include P hDense hGround hTrans in
theorem actualRNCentralPhysicalPrimitives (A:Set Λ) (hA:MeasurableSet A):
    (∀ y:FourMomentum,Commute (p A) (S.U y)) ∧
    (∀ e:ℝ,Commute (p A) (S.cut e))∧
    (∀ (i:ι) (x:Momentum) (j k:ℕ),
      Commute (p A) (S.resolution.band j * (F.form i).block x j k * S.resolution.band k)):=by
  have hu:=actualCommonGraph_U F hDense hGround (actualCommonGraph_atomCovariant hTrans) (p A) (P.graph A hA)
  refine ⟨hu,?_,?_⟩
  · intro e
    exact actualSectorsReadComm S (p A) hu (energySymbol_bounded e)
  · exact actualDiagonalPoint_bandCentral F (p A) (P.graph A hA) hu

variable (hGen:IsTranslationGenerator S 0 (F.susy.P 0)) (K:ActualOperators8Labels F)
include P hDense hGround hTrans K in
theorem actualRNCentralPhysicalCutCharges (A:Set Λ) (hA:MeasurableSet A)
    {e:ℝ} (he:0≤e) (i:Fin 2):
    Commute (p A) (F.susy.cutQ hGen.cutoff he i)∧Commute (p A) (F.susy.cutBar hGen.cutoff he i):=
  actualCommonGraph_physicalCutCharges hDense hGround hTrans (p A) (P.graph A hA) hGen K he i

#print axioms XuGap.actualRNCentralPhysicalPrimitives
#print axioms XuGap.actualRNCentralPhysicalCutCharges
end XuGap
