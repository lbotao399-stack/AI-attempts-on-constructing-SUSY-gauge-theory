import XuGap.ActualCommonRNSpectralOriginalClosureAE
import XuGap.ActualCommonRNSpectralSelectedPhysicalReadFamily
import XuGap.ActualCommonRNSpectralPrimaryPhysicalWindowRead
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace XuGap.NativeSchwartz
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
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
  (f:ℕ→FourMomentum→ℂ) (idx:ℕ→ℕ)
  (hf:∀ n,BoundedSymbol (f n))
  (hRead:∀ n,B (idx n)=S.read (f n))
  (hApprox:∀ n,ActualCompactApprox (f n))

include hDense hGround hTrans hB hRead hf hApprox in
/-- One actual central point simultaneously has the exact selected
JointSpectrum and ALL registered original bounded physical reads.
The selected JointSpectrum is defined from the same closure record.
No independent cut, heat-wave, inverse or translation operator equality. -/
theorem actualOriginalPhysicalSpectrumBinding_ae:
    let D:=actualCompleteSpectralSeed S B
    let w:=actualOriginalSpectralVectorRoster (S:=S) base B
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      letI:=actualGramFiber_complete G h.1 h.2
      ∃ K:ActualRNClosureSpectrum S D (actualGramFiberBasis G h.1 h.2)
        actualRNPrimitiveRoster_step (actualCompleteSpectralReal_mem S B),
      ∀ n,K.spectrum.read (f n)=K.R ⟨B (idx n),
        subset_closure ⟨actualCompleteSpectralOldCode (idx n),actualCompleteSpectralOld_read S B _⟩⟩:=by
  dsimp only
  let D:=actualCompleteSpectralSeed S B
  let w:=actualOriginalSpectralVectorRoster (S:=S) base B
  have hF(n:ℕ):S.read (f n)∈closure (range D):=by
    rw [←hRead n]
    exact subset_closure ⟨actualCompleteSpectralOldCode (idx n),actualCompleteSpectralOld_read S B _⟩
  filter_upwards [actualOriginalClosureSpectrum_ae p P hDense hGround hTrans base B hB,
    actualRNSelectedPhysicalReadFamily_ae p P hDense hGround hTrans w D actualRNPrimitiveRoster_step
      (actualRNPrimitiveRoster_step_read base D) (actualCompleteSpectralComplex_mem S B) f hf hF hApprox] with l hl hr
  intro h
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  letI:=actualGramFiber_complete G h.1 h.2
  obtain ⟨K⟩:=hl h
  refine ⟨K,fun n=>?_⟩
  have hK(g:C_c(FourMomentum,ℂ)):K.spectrum.read (⇑g)=K.R ⟨S.read (⇑g),actualCompleteSpectralComplex_mem S B g⟩:=K.compact g
  have he:=hr h K.R K.cont.continuous K.basis K.spectrum hK n
  exact he.trans (congrArg K.R (Subtype.ext (hRead n).symm))
#print axioms actualOriginalPhysicalSpectrumBinding_ae
end XuGap.NativeSchwartz
