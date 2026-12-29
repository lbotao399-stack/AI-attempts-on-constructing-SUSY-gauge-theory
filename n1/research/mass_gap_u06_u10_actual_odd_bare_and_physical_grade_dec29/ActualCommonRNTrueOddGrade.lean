import XuGap.ActualCommonRNOddRoster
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
  (w:ℕ→H) (l:ℕ→List (ActualGroundAtom F)) (e o:ℕ→ℕ)
  (he:∀ n,w (e n)=actualGroundAtomColumn (l n) F.vacuum)
  (ho:∀ n,w (o n) = -w (e n))
include hDense hGround hTrans hP he ho in
/-- Actual original Short variance supplies a nonzero odd state on the
selected physical grade, when the literal grade primitive has been
registered on the same original odd roster. The selected odd vector
is not independently postulated. -/
theorem actualRNTrueOddGrade_ae (c:ℝ) (hc:0<c)
    (hlim:Tendsto (fun n=>‖actualGroundAtomCorner ((l n).reverse.map ActualGroundAtom.back++l n) F.vacuum-
      (c:ℂ)•(F.vacuum:H)‖^2) atTop (𝓝 0)):
    ∀ᵐ x ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w x,
      let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) x
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∀ T:actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2,
      (∀ n,T (actualGramFiberBasis G h.1 h.2 (e n))=actualGramFiberBasis G h.1 h.2 (o n))→
      ∃ v:actualGramFiber G h.1 h.2,v≠0∧T v= -v:=by
  filter_upwards [actualRNOddRoster_nonzero p P hDense hGround hTrans hP w l e he c hc hlim,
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
  have hh:(actualRatComplex ((-1,0):ℚ×ℚ))•w (e n)=w (o n):=by rw [hneg,neg_one_smul,ho]
  simpa only [hneg,neg_one_smul] using ((hlin h).2 (e n) (o n) (-1,0) hh).symm
#print axioms XuGap.actualRNTrueOddGrade_ae
end XuGap
