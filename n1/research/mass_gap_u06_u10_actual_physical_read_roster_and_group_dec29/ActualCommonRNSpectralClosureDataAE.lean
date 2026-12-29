import XuGap.ActualCommonRNSpectralRieszMassAE
import XuGap.ActualCommonRNSpectralCompactUnitSup
import XuGap.ActualCommonRNSpectralClosureData
import XuGap.ActualCommonRNSpectralCompactCost
import XuGap.ActualCommonRNSpectralUniformStrong
noncomputable section
open Set MeasureTheory Filter Topology
open scoped CompactlySupported InnerProductSpace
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
  (w:ℕ→H) (B:ℕ→H→L[ℂ]H) (r:ℕ→ℕ→ℕ) (hr:∀ n i,w (r n i)=B n (w i))
  (u:ℕ→ℕ) (hu:∀ n,B (u n)=S.read (actualCompactRealSymbol (actualCompactUnit n)))
  (hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range B))


include hDense hGround hTrans hr hu in
/-- A common conull original central point carries its actual RN closure,
its actual finite scalar measures, and the constructed complete joint
spectrum simultaneously. The closure and spectrum cannot be chosen
independently. -/
theorem actualRNClosureSpectrum_ae
    (hB:∀ n A,MeasurableSet A→Commute (p A) (B n))
    (hSub:∀ n m:ℕ,∃ k:ℕ,B k=B n-B m)
    (hMul:∀ n m:ℕ,∃ k:ℕ,B k=B n*B m)
    (hAdd:∀ n m:ℕ,∃ k:ℕ,B k=B n+B m)
    (hStar:∀ n:ℕ,∃ k:ℕ,B k=star (B n))
    (hSmul:∀ (a:ℚ×ℚ) (n:ℕ),∃ k:ℕ,B k=actualRatComplex a•B n):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      letI:=actualGramFiber_complete G h.1 h.2
      Nonempty (ActualRNClosureSpectrum S B (actualGramFiberBasis G h.1 h.2) r hMem):=by
  filter_upwards [actualRNPrimitiveActualClosureCstar_ae p P hDense hGround hTrans w B r hr hB hSub hMul hAdd hStar hSmul,
    actualRNCompactMeasureMass_ae p P hDense hGround hTrans w B r hr u hu hMem] with l hl hm
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  letI:=actualGramFiber_complete G h.1 h.2
  obtain ⟨R,hR,hBasis,hCost,⟨hmC,hmL⟩,⟨haC,haL⟩,⟨hcC,hcL⟩,⟨hsC,hsL⟩⟩:=hl h
  exact ⟨⟨R,hR,hBasis,hCost,hmC,hmL,haC,haL,hcC,hcL,hsC,hsL,
    hm h R hBasis hCost haC haL hcC hcL hmC hmL hsC hsL⟩⟩
#print axioms XuGap.actualRNClosureSpectrum_ae
end XuGap
