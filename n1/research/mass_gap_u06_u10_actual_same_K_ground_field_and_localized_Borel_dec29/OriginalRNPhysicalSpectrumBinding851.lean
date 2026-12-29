import XuGap.OriginalRNPhysicalCutRead851
import XuGap.ActualCommonRNSpectralOriginalPhysicalBinding
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace XuGap.NativeSchwartz
variable {H ι Λ I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Encodable I] (L:I→Momentum→Momentum)
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (base:ℕ→H) (B:ℕ→H→L[ℂ]H)
  (hB:∀ n A,MeasurableSet A→Commute (p A) (B n))
  (hU:∀ A,MeasurableSet A→∀ x,Commute (p A) (S.U x))

include hDense hGround hTrans hB hU in
/-- Actual compact spectral selection with a single closure and all original physical symbols. -/
theorem originalRNPhysicalSpectrumBinding851 :
    let B0:=originalRNPhysicalCutSeed851 L S B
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
  dsimp only
  let B0:=originalRNPhysicalCutSeed851 L S B
  have hb:∀ n A,MeasurableSet A→Commute (p A) (B0 n):=fun n A ha=>
    originalRNPhysicalCutSeed_center851 L S B (p A) (fun k=>hB k A ha) (hU A ha) n
  filter_upwards [actualOriginalPhysicalSpectrumBinding_ae p P hDense hGround hTrans base B0 hb
    (originalRNPhysicalCutFamily851 L) (originalRNPhysicalCutFamilyIdx851 (I:=I))
    (originalRNPhysicalCutFamilyBounded851 L) (originalRNPhysicalCutFamilyRead851 L S B)
    (originalRNPhysicalCutFamilyApprox851 L)] with l hl
  intro h
  let w:=actualOriginalSpectralVectorRoster (S:=S) base B0
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  letI:=actualGramFiber_complete G h.1 h.2
  obtain ⟨K,hK⟩:=hl h
  refine ⟨K,fun n=>?_⟩
  have hm:B0 (originalRNPhysicalCutFamilyIdx851 (I:=I) n)∈closure (range (actualCompleteSpectralSeed S B0)):=
    subset_closure ⟨actualCompleteSpectralOldCode _,actualCompleteSpectralOld_read S B0 _⟩
  have he:=originalRNPhysicalCutFamilyRead851 L S B n
  have hm':S.read (originalRNPhysicalCutFamily851 L n)∈closure (range (actualCompleteSpectralSeed S B0)):=he ▸ hm
  refine ⟨hm',?_⟩
  have hh : (⟨S.read (originalRNPhysicalCutFamily851 L n),hm'⟩ : closure (range (actualCompleteSpectralSeed S B0)))=⟨B0 (originalRNPhysicalCutFamilyIdx851 (I:=I) n),hm⟩:=Subtype.ext he.symm
  exact (congrArg K.R hh).trans (hK n).symm

#print axioms originalRNPhysicalSpectrumBinding851
end XuGap.NativeSchwartz
