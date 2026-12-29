import XuGap.ActualCommonRNPrimitiveClosureComplex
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
/-- The actual norm completion acts by a contractive multiplicative map on
the same completed RN fibers. This uses only the literal original roster
relations and does not assume an independent fiber representation. -/
theorem actualRNPrimitiveActualClosureCstar_ae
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
      ∃ R:closure (range B)→actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2,
        UniformContinuous R ∧
        (∀ n i,R ⟨B n,subset_closure (mem_range_self n)⟩ (actualGramFiberBasis G h.1 h.2 i)=
          actualGramFiberBasis G h.1 h.2 (r n i))∧
        (∀ x y,dist (R x) (R y)≤dist x y)∧
        (∃ hClosed:∀ x y:closure (range B),(x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B),
          ∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hClosed x y⟩=R x*R y)∧
        (∃ hClosed:∀ x y:closure (range B),(x:H→L[ℂ]H)+(y:H→L[ℂ]H)∈closure (range B),
          ∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)+(y:H→L[ℂ]H),hClosed x y⟩=R x+R y)∧
        (∃ hClosed:∀ c:ℂ,∀ x:closure (range B),c•(x:H→L[ℂ]H)∈closure (range B),
          ∀ c:ℂ,∀ x:closure (range B),R ⟨c•(x:H→L[ℂ]H),hClosed c x⟩=c•R x)∧
        (∃ hClosed:∀ x:closure (range B),star (x:H→L[ℂ]H)∈closure (range B),
          ∀ x:closure (range B),R ⟨star (x:H→L[ℂ]H),hClosed x⟩=star (R x)):=by
  filter_upwards [actualRNPrimitiveActualClosure_ae p P hDense hGround hTrans w B r hr hB hSub,
    actualRNPrimitiveLinearAlgebra_ae p P hDense hGround hTrans w B r hr,
    actualRNPrimitiveStar_ae p P hDense hGround hTrans w B r hr hB] with l hl hh hs
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  letI:=actualGramFiber_complete G h.1 h.2
  obtain ⟨R,hR,hT,hD⟩:=hl h
  let T:=fun n:ℕ=>R ⟨B n,subset_closure (mem_range_self n)⟩
  refine ⟨R,hR,hT,hD,?_,?_,?_,?_⟩
  · apply actualPrimitiveClosureMul B hMul R hR.continuous
    intro n m k hk
    exact ((hh h T hT).1 n m k hk.symm).symm
  · apply actualPrimitiveClosureAdd B hAdd R hR.continuous
    intro n m k hk
    exact ((hh h T hT).2.2.1 n m k hk.symm).symm
  · apply actualPrimitiveClosureComplex B hSmul R hR.continuous
    intro a n k hk
    exact ((hh h T hT).2.2.2 n k a hk.symm).symm
  · apply actualPrimitiveClosureStar B hStar R hR.continuous
    intro n k hk
    have he:=hs h T hT n k (by rw [←ContinuousLinearMap.star_eq_adjoint,hk])
    rw [←ContinuousLinearMap.star_eq_adjoint] at he
    exact he.symm
#print axioms XuGap.actualRNPrimitiveActualClosureCstar_ae
end XuGap
