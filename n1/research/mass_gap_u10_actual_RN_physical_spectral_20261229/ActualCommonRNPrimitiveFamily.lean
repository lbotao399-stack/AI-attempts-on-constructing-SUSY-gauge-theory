import XuGap.ActualCommonRNActualGroundCut
import XuGap.ActualCommonRNGramMeasurable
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
  (w:ℕ→H)
  (B:ℕ→H→L[ℂ]H)
  (r:ℕ→ℕ→ℕ) (hr:∀ n i,w (r n i)=B n (w i))
  (hB:∀ n A,MeasurableSet A→Commute (p A) (B n))

include hDense hGround hTrans hr hB in
/-- All countably many original bounded primitives act on one conull
Gram carrier, and all their coefficient functions are actual RN
entries. This supplies measurability on the fundamental family. -/
theorem actualRNPrimitiveFamily_ae:
    (∀ n i j,Measurable (fun l=>actualCommonCentralRNGram p P (w i) (w (r n j)) l))∧
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∃ T:ℕ→actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2,
        (∀ n i,T n (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (r n i))∧
        (∀ n v,‖T n v‖≤‖B n‖*‖v‖)∧
        (∀ n i j,⟪actualGramFiberBasis G h.1 h.2 i,T n (actualGramFiberBasis G h.1 h.2 j)⟫_ℂ=
          actualCommonCentralRNGram p P (w i) (w (r n j)) l):=by
  refine ⟨fun n i j=>actualCommonCentralRNGram_measurable p P (w i) (w (r n j)),?_⟩
  have he:=ae_all_iff.2 (fun n=>actualRNPrimitiveActual_ae p P hDense hGround hTrans (B n) (hB n) w (r n) (hr n))
  filter_upwards [he] with l hl
  intro h
  dsimp only
  let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) l
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  choose T hT hBound using (fun n=>hl n h)
  refine ⟨T,hT,hBound,?_⟩
  intro n i j
  rw [hT,actualGramFiberBasis_read]

#print axioms XuGap.actualRNPrimitiveFamily_ae
end XuGap
