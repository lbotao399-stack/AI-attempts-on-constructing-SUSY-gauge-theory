import XuGap.ActualCommonRNTrueWordDense
import XuGap.ActualCommonRNPrimitiveBasisLinear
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
  (w:ℕ→H)
inductive ActualRNWordExpression
  | word:ℕ→ActualRNWordExpression
  | add:ActualRNWordExpression→ActualRNWordExpression→ActualRNWordExpression
  | scale:(ℚ×ℚ)→ActualRNWordExpression→ActualRNWordExpression
include hDense hGround hTrans in
/-- Original actual word roster contains rational combinations. Their
selected values belong to the genuine generated module, not a separate
dense set with no physical word interpretation. All original exact
addition/scalar relations are inherited from the same RN reads. -/
theorem actualRNTrueWordGenerated_ae (e:ActualRNWordExpression→ℕ)
    (hAdd:∀ a b,w (e (.add a b))=w (e a)+w (e b))
    (hScale:∀ c a,w (e (.scale c a))=actualRatComplex c•w (e a)):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∀ V:Submodule ℂ (actualGramFiber G h.1 h.2),
      (∀ n,actualGramFiberBasis G h.1 h.2 (e (.word n))∈V)→
      ∀ a,actualGramFiberBasis G h.1 h.2 (e a)∈V:=by
  filter_upwards [actualRNGramFiberLinear_ae p P hDense hGround hTrans w] with l hl
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  intro V hWord a
  induction a with
  | word n=>exact hWord n
  | add a b ha hb=>
    rw [←(hl h).1 _ _ _ (hAdd a b).symm]
    exact V.add_mem ha hb
  | scale c a ha=>
    rw [←(hl h).2 _ _ _ (hScale c a).symm]
    exact V.smul_mem _ ha
#print axioms XuGap.actualRNTrueWordGenerated_ae
end XuGap
