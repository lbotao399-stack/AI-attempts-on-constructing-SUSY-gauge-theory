import XuGap.ActualCommonRNSpectralUniformStrong
import XuGap.OriginalRNReadMultiplierNorm851
noncomputable section
open Set Filter Topology MeasureTheory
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
 (w:ℕ→H) (B:ℕ→H→L[ℂ]H) (r:ℕ→ℕ→ℕ)
 (hr:∀ n i,w (r n i)=B n (w i))
 (idx:ℕ→ℕ) (hBound:∀ n,‖B (idx n)‖≤1)
 (hStrong:∀ v:H,Tendsto (fun n=>B (idx n) v) atTop (𝓝 v))
include hDense hGround hTrans hr hStrong in
/-- Actual same roster strong approximate identity holds for every closure read on the
same original basis, with no second independent R. -/
theorem originalRNPhysicalApproximateUnitGeneric851:
    ∃ σ:ℕ→ℕ,Tendsto σ atTop atTop ∧
      ∀ᵐ l ∂actualCommonCenterMeasure p P,
        ∀ h:ActualRNGramGood p P w l,
        let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
        letI:=actualGramFiberNorm G h.1 h.2
        letI:=actualGramFiberInner G h.1 h.2
        ∀ T:ℕ→actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2,
        (∀ n i,T n (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (r (idx n) i))→
        (∀ n v,‖T n v‖≤‖v‖)→
        ∀ v,Tendsto (fun n=>T (σ n) v) atTop (𝓝 v):=by
  have hs:∀ i,Tendsto (fun n=>w (r (idx n) i)) atTop (𝓝 (w i)):=by
    intro i
    simpa only [hr] using hStrong (w i)
  obtain ⟨σ,hσ,hS⟩:=actualRNStrongBasisSubsequence p P hDense hGround hTrans w
    (fun n=>r (idx n)) id hs
  refine ⟨σ,hσ,?_⟩
  filter_upwards [hS] with l hl
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  intro T hT hNorm z
  have hb (i:ℕ):Tendsto (fun n=>T (σ n) (actualGramFiberBasis G h.1 h.2 i))
        atTop (𝓝 (actualGramFiberBasis G h.1 h.2 i)):=by
    have he : (fun n=>T (σ n) (actualGramFiberBasis G h.1 h.2 i))=
      fun n=>actualGramFiberBasis G h.1 h.2 (r (idx (σ n)) i):=funext (fun n=>hT (σ n) i)
    rw [he]
    exact hl h i
  have hh:=actualGramFiberStrongOfBasis G h.1 h.2 (T ∘ σ) 1
    (fun n=>hNorm (σ n)) (by simp) (by simpa only [Function.comp_apply,ContinuousLinearMap.one_apply] using hb) z
  simpa only [Function.comp_apply,ContinuousLinearMap.one_apply] using hh
#print axioms originalRNPhysicalApproximateUnitGeneric851
end XuGap
