import XuGap.ActualCommonCentralProbability
import XuGap.OriginalRNPhysicalChargeRegister851
import XuGap.ActualCommonGraphCutCharges
namespace XuGap
noncomputable section
open Set MeasureTheory
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
 [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
 (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
 (hGround:S.cut 0 F.vacuum=F.vacuum)
 (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
 (hGen:IsTranslationGenerator S 0 (F.susy.P 0))
 (K:ActualOperators8Labels F)
 (B:ℕ→H→L[ℂ]H)
def originalRNPhysicalChargeSeedEval851:ℕ⊕(Bool×Fin 2×ℕ)→H→L[ℂ]H
 | .inl n=>B n
 | .inr (b,i,k)=>originalRNPhysicalChargeCol851 S F.susy hGen.cutoff b i k
def originalRNPhysicalChargeSeed851 (n:ℕ):H→L[ℂ]H:=
  originalRNPhysicalChargeSeedEval851 hGen B ((Encodable.decode n).getD (.inl 0))
theorem originalRNPhysicalChargeSeed_read851 (e:ℕ⊕(Bool×Fin 2×ℕ)):
    originalRNPhysicalChargeSeed851 hGen B (Encodable.encode e)=originalRNPhysicalChargeSeedEval851 hGen B e:=by
  simp [originalRNPhysicalChargeSeed851,Encodable.encodek]
include hDense hGround hTrans K P in
theorem originalRNPhysicalChargeSeed_center851 (hB:∀ n U,MeasurableSet U→Commute (p U) (B n)) (n:ℕ)
 (U:Set Λ) (hU:MeasurableSet U):
    Commute (p U) (originalRNPhysicalChargeSeed851 hGen B n):=by
  unfold originalRNPhysicalChargeSeed851
  generalize (Encodable.decode (α:=ℕ⊕(Bool×Fin 2×ℕ)) n).getD (.inl 0)=e
  rcases e with n|⟨b,i,k⟩
  · exact hB n U hU
  · have hc:=actualCommonGraph_U F hDense hGround (actualCommonGraph_atomCovariant hTrans) (p U) (P.graph U hU)
    have hb:Commute (p U) (S.resolution.band k):=actualSectorsReadComm S (p U) hc (slice_bounded k)
    have hQ:=actualCommonGraph_physicalCutCharges hDense hGround hTrans (p U) (P.graph U hU)
      hGen K (show 0≤(k:ℝ)+1 by positivity) i
    cases b
    · exact hQ.1.mul_right hb
    · exact hQ.2.mul_right hb
#print axioms originalRNPhysicalChargeSeed_read851
#print axioms originalRNPhysicalChargeSeed_center851
end
end XuGap
