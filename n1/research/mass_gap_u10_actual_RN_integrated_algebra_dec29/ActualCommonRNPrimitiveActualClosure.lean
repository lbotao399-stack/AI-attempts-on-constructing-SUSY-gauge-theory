import XuGap.ActualCommonRNPrimitiveClosure
noncomputable section
open Set MeasureTheory Filter Topology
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
/-- Literal norm closure of original primitive operator range acts in the
same RN carrier, preserving true roster images and operator distances.
This is the norm-continuous extension used for actual C₀/L¹ integrals. -/
theorem actualRNPrimitiveActualClosure_ae
    (hSub:∀ n m:ℕ,∃ k:ℕ,B k=B n-B m):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∃ R:closure (range B)→actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2,
        UniformContinuous R ∧
        (∀ n i,R ⟨B n,subset_closure (mem_range_self n)⟩ (actualGramFiberBasis G h.1 h.2 i)=
          actualGramFiberBasis G h.1 h.2 (r n i))∧
        (∀ x y,dist (R x) (R y)≤dist x y):=by
  filter_upwards [actualRNPrimitiveNormDistance_ae p P hDense hGround hTrans w B r hr hB hSub] with l hl
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  letI:=actualGramFiber_complete G h.1 h.2
  obtain ⟨T,hT,hD⟩:=hl h
  have hd:∀ n m,dist (T n) (T m)≤dist (B n) (B m):=by
    simpa only [dist_eq_norm] using hD
  obtain ⟨R,hR,he,hd⟩:=actualPrimitiveClosureExtend B T hd
  exact ⟨R,hR,fun n i=>by rw [he,hT],hd⟩

#print axioms XuGap.actualRNPrimitiveActualClosure_ae
end XuGap
