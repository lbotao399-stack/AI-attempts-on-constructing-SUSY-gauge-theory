import XuGap.ActualCommonRNSpectralRieszMassAE
import XuGap.ActualCommonRNSpectralCompactUnitSup
import XuGap.ActualCommonRNSpectralSelectedJoint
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
/-- Construct a joint spectrum on the same actual common RN Hilbert
completion, with exact compact original reads. The true actual
nondegeneracy pays normalized mass. No independently assumed selected
JointSpectrum record. -/
theorem actualRNSelectedJointSpectrum_ae:
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      letI:=actualGramFiber_complete G h.1 h.2
      ∀ (R:closure (range B)→actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2),
      (∀ n i,R ⟨B n,subset_closure (mem_range_self n)⟩ (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (r n i))→
      (∀ x y,dist (R x) (R y)≤dist x y)→
      ∀ (hA:∀ x y:closure (range B),(x:H→L[ℂ]H)+(y:H→L[ℂ]H)∈closure (range B)),
      ∀ (hAR:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)+(y:H→L[ℂ]H),hA x y⟩=R x+R y),
      ∀ (hC:∀ c:ℂ,∀ x:closure (range B),c•(x:H→L[ℂ]H)∈closure (range B)),
      ∀ (hCR:∀ c:ℂ,∀ x:closure (range B),R ⟨c•(x:H→L[ℂ]H),hC c x⟩=c•R x),
      ∀ (hM:∀ x y:closure (range B),(x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B)),
      ∀ (hMR:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hM x y⟩=R x*R y),
      ∀ (hS:∀ x:closure (range B),star (x:H→L[ℂ]H)∈closure (range B)),
      ∀ (hSR:∀ x:closure (range B),R ⟨star (x:H→L[ℂ]H),hS x⟩=star (R x)),
      ∃ J:JointSpectrum (actualGramFiber G h.1 h.2),
        (∀ f:C_c(FourMomentum,ℂ),J.read (⇑f)=actualCompactSelectedComplexRead S B R hMem hA hC f)∧
        (∀ v,J.μ v=actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v):=by
  filter_upwards [actualRNCompactMeasureMass_ae p P hDense hGround hTrans w B r hr u hu hMem] with l hl
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  letI:=actualGramFiber_complete G h.1 h.2
  intro R hR hD hA hAR hC hCR hM hMR hS hSR
  have hm:=hl h R hR hD hA hAR hC hCR hM hMR hS hSR
  let J:=actualSelectedJointSpectrum S B R hMem hA hAR hC hCR hM hMR hS hSR hm
  refine ⟨J,?_,fun _=>rfl⟩
  intro f
  exact actualSelectedBorelOp_compact S B R hMem hA hAR hC hCR hM hMR hS hSR hm f
#print axioms XuGap.actualRNSelectedJointSpectrum_ae
end XuGap
