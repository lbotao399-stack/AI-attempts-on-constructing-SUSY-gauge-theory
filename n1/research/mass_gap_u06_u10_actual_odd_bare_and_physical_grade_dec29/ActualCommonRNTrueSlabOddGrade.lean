import XuGap.ActualCommonRNBoundedSlabOdd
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
  (hP:ActualCentralPVMCyclicSimple (F:=F) p)
  (w:ℕ→H) (O:ℕ→H→L[ℂ]H)
  (hO:∀ n B,MeasurableSet B→Commute (p B) (O n))
  (e g:ℕ→ℕ) (he:∀ n,w (e n)=O n F.vacuum)
  (hGrade:∀ n,F.grade.sign*O n= -(O n*F.grade.sign))
  (hg:∀ i,w (g i)=F.grade.sign (w i))
  (scale:ℕ→ℝ) (hscale:∀ n,0≤scale n)
include hDense hGround hTrans hP hO he hscale hGrade hg in
/-- Literal original positive-time Short slabs, not compact real-time
substitutes, supply nonzero odd states on the actual selected physical
grade. The loss of even vacuum degeneracy is not a separate assumption.
The original slab grade is the charge/spin parity on the SAME O. -/
theorem actualRNTrueSlabOddGrade_ae (c:ℝ) (hc:0<c) (limit:ℕ→ℝ)
    (hmean:Tendsto (fun n=>‖O n F.vacuum‖^2) atTop (𝓝 c))
    (hheat:∀ T:ℕ,Tendsto (fun n=>‖S.read (actualPhysicalHeatSymbol ((T:ℝ)*scale n))
      (ContinuousLinearMap.adjoint (O n) (O n F.vacuum))‖^2) atTop (𝓝 (limit T)))
    (hfree:Tendsto limit atTop (𝓝 (c^2))):
    ∀ᵐ x ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w x,
      let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) x
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∀ T:actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2,
      (∀ i,T (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (g i))→
      ∃ v:actualGramFiber G h.1 h.2,v≠0∧T v= -v:=by
  have ho(n:ℕ):w (g (e n))= -w (e n):=by
    rw [hg,he]
    have hh:=congrArg (fun X:H→L[ℂ]H=>X F.vacuum) (hGrade n)
    simpa only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.neg_apply,F.evenVacuum] using hh
  filter_upwards [actualRNBoundedSlabOdd_nonzero p P hDense hGround hTrans hP w O hO e he scale hscale c hc limit hmean hheat hfree,
    actualRNGramFiberLinear_ae p P hDense hGround hTrans w] with x hx hlin
  intro h
  dsimp only
  let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) x
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  intro T hT
  obtain ⟨n,hn⟩:=hx h
  refine ⟨actualGramFiberBasis G h.1 h.2 (e n),hn,?_⟩
  rw [hT]
  have hneg:actualRatComplex ((-1,0):ℚ×ℚ)=(-1:ℂ):=by
    apply Complex.ext
    · change (((-1:ℚ):ℝ)) = (-1:ℂ).re; norm_num
    · change (((0:ℚ):ℝ)) = (-1:ℂ).im; norm_num
  have hh:(actualRatComplex ((-1,0):ℚ×ℚ))•w (e n)=w (g (e n)):=by rw [hneg,neg_one_smul,ho]
  simpa only [hneg,neg_one_smul] using ((hlin h).2 (e n) (g (e n)) (-1,0) hh).symm
#print axioms XuGap.actualRNTrueSlabOddGrade_ae
end XuGap
