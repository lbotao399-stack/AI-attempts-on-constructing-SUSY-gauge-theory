import XuGap.ActualCommonRNTrueOddGrade
import XuGap.ActualCommonRNOriginalOddAtom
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
  (w:ℕ→H) (A:ℕ→ActualGroundAtom F) (e:ℕ→ℕ) (g:ℕ→ℕ)
  (he:∀ n,w (e n)=actualGroundAtomColumn [A n] F.vacuum)
  (hA:∀ n,(A n).par=true)
  (hg:∀ i,w (g i)=F.grade.sign (w i))
include hDense hGround hTrans hP he hA hg in
/-- Same actual original one-odd-label Short field and original Γ
give a nonzero odd state on the actual selected Gram carrier.
The sole nonzero supplier is literal original two/four-read variance. -/
theorem actualRNOriginalOddSelected_ae (c:ℝ) (hc:0<c)
    (hlim:Tendsto (fun n=>‖actualGroundAtomCorner ([A n].reverse.map ActualGroundAtom.back++[A n]) F.vacuum-
      (c:ℂ)•(F.vacuum:H)‖^2) atTop (𝓝 0)):
    ∀ᵐ x ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w x,
      let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) x
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∀ T:actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2,
      (∀ i,T (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (g i))→
      ∃ v:actualGramFiber G h.1 h.2,v≠0∧T v= -v:=by
  have hp(n:ℕ):w (g (e n))= -w (e n):=by
    rw [hg,he]
    exact actualRNOriginalOddAtom (A n) (hA n) hGround
  filter_upwards [actualRNTrueOddGrade_ae p P hDense hGround hTrans hP w (fun n=>[A n]) e (g∘e) he hp c hc hlim] with x hx
  intro h
  dsimp only
  intro T hT
  exact hx h T (fun n=>hT (e n))
#print axioms XuGap.actualRNOriginalOddSelected_ae
end XuGap
