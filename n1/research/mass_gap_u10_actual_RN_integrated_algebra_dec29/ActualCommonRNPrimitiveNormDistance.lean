import XuGap.ActualCommonRNPrimitiveStarAlgebra
noncomputable section
open Set MeasureTheory Filter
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
/-- Difference-closed actual primitive roster descends as a contraction
in OPERATOR norm on the original range, not just individual bounds.
Thus its actual norm closure defines the same bounded *-representation. -/
theorem actualRNPrimitiveNormDistance_ae
    (hSub:∀ n m:ℕ,∃ k:ℕ,B k=B n-B m):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∃ T:ℕ→actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2,
        (∀ n i,T n (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (r n i))∧
        (∀ n m,‖T n-T m‖≤‖B n-B m‖):=by
  obtain ⟨_,hf⟩:=actualRNPrimitiveFamily_ae p P hDense hGround hTrans w B r hr hB
  filter_upwards [hf,actualRNPrimitiveLinearAlgebra_ae p P hDense hGround hTrans w B r hr] with l hf hl
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  obtain ⟨T,hT,hN,_⟩:=hf h
  obtain ⟨_,_,hA,_⟩:=hl h T hT
  refine ⟨T,hT,?_⟩
  intro n m
  obtain ⟨k,hk⟩:=hSub n m
  have ha:B k+B m=B n:=by rw [hk,sub_add_cancel]
  have he:T n-T m=T k:=(eq_sub_of_add_eq (hA k m n ha)).symm
  rw [he,←hk]
  exact (T k).opNorm_le_bound (norm_nonneg _) (hN k)

#print axioms XuGap.actualRNPrimitiveNormDistance_ae
end XuGap
