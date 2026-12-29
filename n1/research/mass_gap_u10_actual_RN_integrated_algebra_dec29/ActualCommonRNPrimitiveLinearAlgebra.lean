import XuGap.ActualCommonRNPrimitiveBasisLinear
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

include hDense hGround hTrans hr in
/-- Countable bounded primitive family inherits actual algebra relations
at one conull point: multiplication, unit, addition and rational complex
scaling. Applicable to the actual integrated L¹ representation roster. -/
theorem actualRNPrimitiveLinearAlgebra_ae:
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∀ T:ℕ→actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2,
      (∀ n i,T n (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (r n i))→
      (∀ n m k,B n*B m=B k→T n*T m=T k)∧(∀ n,B n=1→T n=1)∧
      (∀ n m k,B n+B m=B k→T n+T m=T k)∧
      (∀ n k (c:ℚ×ℚ),actualRatComplex c•B n=B k→actualRatComplex c•T n=T k):=by
  filter_upwards [actualRNGramFiberLinear_ae p P hDense hGround hTrans w] with l hl
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  intro T hT
  obtain ⟨hMul,hOne⟩:=actualRNPrimitiveAlgebra p P w l h B r hr T hT
  obtain ⟨hAdd,hSmul⟩:=hl h
  refine ⟨hMul,hOne,?_,?_⟩
  · intro n m k he
    apply actualGramFiber_boundedUnique
    intro i
    rw [ContinuousLinearMap.add_apply,hT,hT,hT]
    apply hAdd
    rw [hr,hr,hr,←ContinuousLinearMap.add_apply,he]
  · intro n k c he
    apply actualGramFiber_boundedUnique
    intro i
    rw [ContinuousLinearMap.smul_apply,hT,hT]
    apply hSmul
    rw [hr,hr,←ContinuousLinearMap.smul_apply,he]

#print axioms XuGap.actualRNPrimitiveLinearAlgebra_ae
end XuGap
