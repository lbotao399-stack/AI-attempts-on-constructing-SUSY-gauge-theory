import XuGap.ActualCommonRNPrimitiveLinearAlgebra
noncomputable section
open Set MeasureTheory Filter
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
/-- Actual original full heat matrices at countably many rational
parameters and actual heat-wave symbols, included in the SAME central
primitive roster, inherit the exact heat compatibility. No separate
per-fiber raw matrices or independent normalization chosen. -/
theorem actualRNHeatCompat_ae
    (m:ℕ→ℚ→ℕ) (t:ℚ→ℕ) (prod:ℕ→ℚ→ℚ→ℕ)
    (hProd:∀ (i:ℕ) (r s:ℚ),0 < r → r ≤ s →B (prod i r s)=B (t (s-r))*B (m i r))
    (hHeat:∀ (i:ℕ) (r s:ℚ),0 < r → r ≤ s →B (m i s)=B (prod i r s)*B (t (s-r))) :
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∃ T:ℕ→actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2,
        (∀ n i,T n (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (r n i))∧
        (∀ n,‖T n‖≤‖B n‖)∧
        (∀ (i:ℕ) (r s:ℚ),0 < r → r ≤ s →T (m i s)=T (t (s-r))*T (m i r)*T (t (s-r))):=by
  obtain ⟨_,hf⟩:=actualRNPrimitiveFamily_ae p P hDense hGround hTrans w B r hr hB
  filter_upwards [hf,actualRNPrimitiveLinearAlgebra_ae p P hDense hGround hTrans w B r hr] with l hf hl
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  obtain ⟨T,hT,hN,_⟩:=hf h
  have hMul:∀ n m k,B n*B m=B k→T n*T m=T k:=(hl h T hT).1
  refine ⟨T,hT,fun n=>(T n).opNorm_le_bound (norm_nonneg _) (hN n),?_⟩
  intro i r0 s h₁ h₂
  rw [hMul _ _ _ (hProd i r0 s h₁ h₂).symm,hMul _ _ _ (hHeat i r0 s h₁ h₂).symm]

#print axioms XuGap.actualRNHeatCompat_ae
end XuGap
