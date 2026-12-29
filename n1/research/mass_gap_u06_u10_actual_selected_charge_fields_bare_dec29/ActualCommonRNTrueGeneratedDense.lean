import XuGap.ActualCommonRNTrueWordGenerated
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
include hDense hGround hTrans in
theorem actualRNTrueGeneratedDense_ae (e:ActualRNWordExpression→ℕ) (enum:ℕ→ActualRNWordExpression)
    (hAdd:∀ a b,w (e (.add a b))=w (e a)+w (e b))
    (hScale:∀ c a,w (e (.scale c a))=actualRatComplex c•w (e a))
    (hE:DenseRange (w∘e∘enum)):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∀ V:Submodule ℂ (actualGramFiber G h.1 h.2),
      (∀ n,actualGramFiberBasis G h.1 h.2 (e (.word n))∈V)→Dense (V:Set (actualGramFiber G h.1 h.2)):=by
  filter_upwards [actualRNTrueWordGenerated_ae p P hDense hGround hTrans w e hAdd hScale,
    actualRNTrueWordDense_ae p P hDense hGround hTrans w (e∘enum) hE] with l hg hd
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  intro V hW
  apply (hd h).mono
  apply Submodule.span_le.2
  rintro _ ⟨n,rfl⟩
  exact hg h V hW (enum n)
#print axioms XuGap.actualRNTrueGeneratedDense_ae
end XuGap
