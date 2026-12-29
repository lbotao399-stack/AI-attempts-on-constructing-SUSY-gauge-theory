import XuGap.ActualCommonRNPrimitiveLinearAlgebra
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
/-- Original adjoint identities on a countable primitive roster are
actual adjoints on the completed same RN carrier (not just word forms).
The integrated algebra may now use the literal involution. -/
theorem actualRNPrimitiveStar_ae:
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      letI:=actualGramFiber_complete G h.1 h.2
      ∀ T:ℕ→actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2,
      (∀ n i,T n (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (r n i))→
      ∀ n m,ContinuousLinearMap.adjoint (B n)=B m→ContinuousLinearMap.adjoint (T n)=T m:=by
  have he:=ae_all_iff.2 (fun n=>actualRNPrimitiveAdjoint_ae p P hDense hGround hTrans (B n) (hB n) w)
  filter_upwards [he] with l hl
  intro h
  dsimp only
  let G:=fun a b=>actualCommonCentralRNGram p P (w a) (w b) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  letI:=actualGramFiber_complete G h.1 h.2
  intro T hT n m hm
  apply actualGramFiber_boundedUnique
  intro i
  apply actualGramFiber_ext_basis
  intro j
  rw [ContinuousLinearMap.adjoint_inner_right,hT,hT,
    actualGramFiberBasis_read,actualGramFiberBasis_read]
  rw [hr,hr,←hm]
  exact hl n j i

#print axioms XuGap.actualRNPrimitiveStar_ae
end XuGap
