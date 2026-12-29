import XuGap.ActualCommonRNPrimitiveUnique
import XuGap.ActualCommonRNPrimitiveActual
import XuGap.ActualCommonRNProjectedRoster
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
  (hP:ActualCentralPVMCyclicSimple (F:=F) p)
  (w:ℕ→H) (h0:w 0=F.vacuum)
  (r:ℕ→ℕ) (hr:∀ i,w (r i)=S.cut 0 (w i))

include hDense hGround hTrans hr h0 hP in
/-- The original E=S.cut 0 decomposes as the rank-one vacuum
projection on the *constructed* RN Gram fiber, not an assumed
separately selected vacuum. -/
theorem actualRNGroundCut_rankOne_ae:
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∃ T:actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2,
        (∀ i,T (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (r i))∧
        (∀ v,T v=⟪actualGramFiberBasis G h.1 h.2 0,v⟫_ℂ • actualGramFiberBasis G h.1 h.2 0):=by
  obtain ⟨c,hc,hs⟩:=actualRNProjectedRoster_scalarLine p P hDense hGround hTrans hP w h0 w r hr
  have hm:∀ i:ℕ,actualCommonCentralRNGram p P (w 0) (w (r i))=ᵐ[actualCommonCenterMeasure p P] c i:=by
    intro i
    rw [h0,hr i,←hc i]
    exact actualRNScalarGround_mixed p P hDense hGround hTrans (c i)
  have hComm:=actualRNScalarGround_cutComm p P hDense hGround hTrans
  have hAdj:ContinuousLinearMap.adjoint (S.cut 0)=S.cut 0:=by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left,(S.cut_band 0).hermitian]
  have hEq:∀ᵐ l ∂actualCommonCenterMeasure p P,∀ i:ℕ,
      actualCommonCentralRNGram p P (w 0) (w (r i)) l=actualCommonCentralRNGram p P (w 0) (w i) l:=by
    filter_upwards [actualRNPrimitiveAdjoint_ae p P hDense hGround hTrans (S.cut 0) hComm w] with l h
    intro i
    have hh:=h 0 i
    rw [hAdj,←hr i,h0,hGround] at hh
    simpa only [h0] using hh.symm
  filter_upwards [hs,ae_all_iff.2 hm,hEq,
    actualRNPrimitiveActual_ae p P hDense hGround hTrans (S.cut 0) hComm w r hr] with l hs hm he hb
  intro h
  dsimp only
  let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  obtain ⟨T,hT,_⟩:=hb h
  let Ω:=actualGramFiberBasis G h.1 h.2 0
  let R:actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2:=(innerSL ℂ Ω).smulRight Ω
  have e:T=R:=by
    apply actualGramFiber_boundedUnique
    intro i
    rw [hT i,hs h i]
    change c i l • Ω=⟪Ω,actualGramFiberBasis G h.1 h.2 i⟫_ℂ • Ω
    rw [actualGramFiberBasis_read]
    exact congrArg (fun z:ℂ=>z•Ω) ((hm i).symm.trans (he i))
  exact ⟨T,hT,fun v=>by rw [e];rfl⟩

#print axioms XuGap.actualRNGroundCut_rankOne_ae
end XuGap
