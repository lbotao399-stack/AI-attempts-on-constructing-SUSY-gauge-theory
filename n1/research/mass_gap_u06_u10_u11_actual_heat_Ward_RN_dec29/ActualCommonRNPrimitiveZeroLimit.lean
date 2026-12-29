import XuGap.ActualCommonRNPrimitiveNormDistance
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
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
  (hB:∀ n A,MeasurableSet A→Commute (p A) (B n))

include hDense hGround hTrans hr hB in
/-- Any countable literal original vanishing norm-column sequence
stays norm-vanishing for the SAME RN primitive family on the common
fiber; in particular exact local/Ward product residuals. -/
theorem actualRNPrimitiveZeroLimit_ae (q:ℕ→ℕ→ℕ)
    (hlim:∀ k,Tendsto (fun n=>B (q k n)) atTop (𝓝 0)):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∃ T:ℕ→actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2,
        (∀ n i,T n (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (r n i))∧
        (∀ k,Tendsto (fun n=>T (q k n)) atTop (𝓝 0)):=by
  obtain ⟨_,hf⟩:=actualRNPrimitiveFamily_ae p P hDense hGround hTrans w B r hr hB
  filter_upwards [hf] with l hf
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  obtain ⟨T,hT,hN,_⟩:=hf h
  refine ⟨T,hT,fun k=>?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hm:Tendsto (fun n:ℕ=>‖B (q k n)‖) atTop (𝓝 0):=by simpa using (hlim k).norm
  apply squeeze_zero (fun _=>norm_nonneg _) (fun n=>(T (q k n)).opNorm_le_bound (norm_nonneg _) (hN (q k n))) hm

#print axioms XuGap.actualRNPrimitiveZeroLimit_ae
end XuGap
