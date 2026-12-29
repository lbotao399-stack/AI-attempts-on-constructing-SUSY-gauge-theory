import XuGap.OriginalRNPhysicalSpectrumBinding851
import XuGap.OriginalRNPhysicalHeatRoster851
namespace XuGap.NativeSchwartz
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
variable {H ι Λ I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Encodable I] [Encodable ι] (L:I→Momentum→Momentum)
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (M:ι→OriginalU06HeatFamily851 S)
  (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (base:ℕ→H) (B:ℕ→H→L[ℂ]H)
  (hB:∀ n A,MeasurableSet A→Commute (p A) (B n))
include hM hDense hGround hTrans hB in
/-- Bind exact original heat roster to the actual central measure and selected K.
Original heat centrality follows from actual same local field and translation.
No extra pointwise heat or spectral center premise. -/
theorem originalRNPhysicalOriginalBinding851 :
    let B0:=originalRNPhysicalHeatSeed851 L B M
    let D:=actualCompleteSpectralSeed S B0
    let w:=actualOriginalSpectralVectorRoster (S:=S) base B0
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      letI:=actualGramFiber_complete G h.1 h.2
      ∃ K:ActualRNClosureSpectrum S D (actualGramFiberBasis G h.1 h.2)
        actualRNPrimitiveRoster_step (actualCompleteSpectralReal_mem S B0),
      ∀ n,OriginalRNReadEq851 D K.R
        (S.read (originalRNPhysicalCutFamily851 L n))
        (K.spectrum.read (originalRNPhysicalCutFamily851 L n)):=by
  have hu:∀ A,MeasurableSet A→∀ x,Commute (p A) (S.U x):=fun A ha=>
    actualCommonGraph_U F hDense hGround (actualCommonGraph_atomCovariant hTrans) (p A) (P.graph A ha)
  have hb:∀ n A,MeasurableSet A→Commute (p A) (originalU06AlgebraSeed851 B M n):=by
    intro n A ha
    exact originalU06Seed_center851 B M (p A) (fun j=>hB j A ha)
      (fun i r hr=>originalU06ActualPVMHeat851 F M hM hDense hGround hTrans p P A ha i (by exact_mod_cast hr))
      (fun r hr=>actualSectorsReadComm S (p A) (hu A ha)
          (originalWordHeatBounded851 (by exact_mod_cast hr))) n
  exact originalRNPhysicalSpectrumBinding851 L p P hDense hGround hTrans base
    (originalU06AlgebraSeed851 B M) hb hu
#print axioms originalRNPhysicalOriginalBinding851
end
end XuGap.NativeSchwartz
