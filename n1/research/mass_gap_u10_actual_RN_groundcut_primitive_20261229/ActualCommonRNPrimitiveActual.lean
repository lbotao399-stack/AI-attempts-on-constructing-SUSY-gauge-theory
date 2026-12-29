import XuGap.ActualCommonRNPrimitiveRead
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace BigOperators ComplexConjugate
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
  (B:H→L[ℂ]H) (hB:∀ A,MeasurableSet A→Commute (p A) B)
  (w:ℕ→H) (r:ℕ→ℕ) (hr:∀ i,w (r i)=B (w i))

include hDense hGround hTrans hB hr in
/-- Actual bounded primitive decomposes on the canonical Gram fiber:
there is a bounded operator on every common good point with exact
same original roster image and original bound. No arbitrary fitted
operator on a separate fiber. -/
theorem actualRNPrimitiveActual_ae:
    ∀ᵐ x ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w x,
      let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) x
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∃ T:actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2,
        (∀ i,T (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (r i))∧
        (∀ v,‖T v‖≤‖B‖*‖v‖):=by
  filter_upwards [actualRNPrimitiveFree_ae p P hDense hGround hTrans B hB w r hr] with x hx
  intro h
  dsimp only
  let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) x
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  refine ⟨actualGramFiberPrimitive G h.1 h.2 r ‖B‖ (norm_nonneg _) hx,?_,?_⟩
  · exact actualGramFiberPrimitive_basis G h.1 h.2 r ‖B‖ (norm_nonneg _) hx
  · exact actualGramFiberPrimitive_bound G h.1 h.2 r ‖B‖ (norm_nonneg _) hx

#print axioms XuGap.actualRNPrimitiveActual_ae
end XuGap
