import XuGap.ActualCommonRNSpectralStrong
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace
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

include hDense hGround hTrans in
/-- For an original norm-approximation, its exact localized RN mixed-read
coefficients converge along a common subsequence to the literal original
limit coefficient, even when the limit is not a countable primitive. -/
theorem actualRNCoefficientSubsequence (u v:H) (x:ℕ→H)
    (hx:Tendsto x atTop (𝓝 v)):
    ∃ σ:ℕ→ℕ,Tendsto σ atTop atTop∧
      ∀ᵐ l ∂actualCommonCenterMeasure p P,
        Tendsto (fun n=>actualCommonCentralRNGram p P u (x (σ n)) l) atTop
          (𝓝 (actualCommonCentralRNGram p P u v l)):=by
  let w:ℕ→H:=fun n=>match n with
    | 0=>u
    | 1=>v
    | n+2=>x n
  have hw:∀ n,w (n+2)=x n:=fun _=>rfl
  have hS:∀ i:ℕ,Tendsto (fun n=>w (n+2)) atTop (𝓝 (w 1)):=by
    intro i
    simpa only [hw] using hx
  obtain ⟨σ,hσ,hAE⟩:=actualRNStrongBasisSubsequence p P hDense hGround hTrans w
    (fun n _=>n+2) (fun _=>1) hS
  refine ⟨σ,hσ,?_⟩
  filter_upwards [hAE,actualRNGramGood_ae p P w hDense hGround hTrans] with l hl h
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  let a:=actualGramFiberBasis G h.1 h.2 0
  have hc:Continuous (fun z:actualGramFiber G h.1 h.2=>⟪a,z⟫_ℂ):=by fun_prop
  have hT:=hl h 0
  change Tendsto (fun n=>actualGramFiberBasis G h.1 h.2 (σ n+2)) atTop (𝓝 (actualGramFiberBasis G h.1 h.2 1)) at hT
  have hlim:=hc.continuousAt.tendsto.comp hT
  change Tendsto (fun n=>⟪a,actualGramFiberBasis G h.1 h.2 (σ n+2)⟫_ℂ) atTop
      (𝓝 ⟪a,actualGramFiberBasis G h.1 h.2 1⟫_ℂ) at hlim
  unfold a at hlim
  simp_rw [actualGramFiberBasis_read] at hlim
  change Tendsto (fun n=>actualCommonCentralRNGram p P (w 0) (w (σ n+2)) l) atTop
    (𝓝 (actualCommonCentralRNGram p P (w 0) (w 1) l)) at hlim
  simpa only [hw] using hlim

#print axioms XuGap.actualRNCoefficientSubsequence
end XuGap
