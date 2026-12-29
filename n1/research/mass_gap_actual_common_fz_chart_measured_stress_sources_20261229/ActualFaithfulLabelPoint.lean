import XuGap.ActualFaithfulChart
noncomputable section
open MeasureTheory
open scoped InnerProductSpace SchwartzMap ComplexConjugate
namespace XuGap
variable {H ι L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (Z:ContinuumSector S L ι)
  (K:ActualOperators8Labels Z.fields) (A:ActualFreeFZAnchors Z.fields)
  (L₀:ActualFreeLabelClosure Z.fields)
def actualFaithfulLabel (i:ι):ActualFaithfulFieldSpace Z.fields K A:=
  (actualFreeRawPointMultiplet Z.fields K A).null.mkQ (Finsupp.single i 1)
theorem actualFaithfulLabel_real (i:ι) (f:OriginalRealCompactTest) (p:Bool):
    (actualFaithfulPointMultiplet Z.fields K A).smear f p (actualFaithfulLabel Z K A i)=
      if Z.fields.parity i=p then (Z.fields.smear i f.val).act else 0:=by
  rw [actualFaithfulLabel,actualFaithfulPointSmear_mk]
  simp [actualFreePointSmear,Finsupp.linearCombination_single]
theorem actualFaithfulLabel_compact (i:ι) (f:SpaceTest)
    (hf:HasCompactSupport (⇑f:Momentum→ℂ)):
    (actualFaithfulChart Z K A L₀).readTest (Z.fields.parity i) f
      (actualFaithfulLabel Z K A i)=(Z.fields.smear i f).act:=by
  change (actualFaithfulPointMultiplet Z.fields K A).smear (actualChartTest f).1
      (Z.fields.parity i) (actualFaithfulLabel Z K A i)+
    Complex.I • (actualFaithfulPointMultiplet Z.fields K A).smear (actualChartTest f).2
      (Z.fields.parity i) (actualFaithfulLabel Z K A i)=_
  rw [actualFaithfulLabel_real,actualFaithfulLabel_real]
  simp only [if_pos rfl]
  rw [(actualChartTest_eq f hf).1,(actualChartTest_eq f hf).2]
  exact actualPhysicalCompactSmear_split Z i f hf
/-- Exact origin compression of the original physical label, NOT the
possibly different representative selected by the faithful quotient. -/
theorem actualFaithfulLabel_part (i:ι) (E:ℝ):
    (actualFaithfulChart Z K A L₀).part (Z.fields.parity i) E
      (actualFaithfulLabel Z K A i)=originOp (Z.fields.form i) E:=by
  let C:=actualFaithfulChart Z K A L₀
  have h : OriginCompression (S.input E).includeBand
      (fun f=> (Z.fields.smear i f).act) (originOp (Z.fields.form i) E) := by
    intro x y
    let u:=(S.input E).includeBand x
    let w:=(S.input E).includeBand y
    let k:=Z.fields.form i
    refine ⟨fun t=>k.read t u w,k.continuous _ _,(physicalPoint_element _ _ _ _ _).symm,?_⟩
    intro f hf
    rw [←Z.fields.sample i f hf u w]
    rfl
  exact (C.weak E (Z.fields.parity i) (actualFaithfulLabel Z K A i)).unique h
    (actualFaithfulLabel_compact Z K A L₀ i)
theorem actualFaithfulLabel_full (i:ι) (E:ℝ):
    (actualFaithfulChart Z K A L₀).full (actualFaithfulLabel Z K A i) E=
      physicalPoint (Z.fields.form i) E 0:=by
  let C:=actualFaithfulChart Z K A L₀
  have hp:=actualFaithfulLabel_part Z K A L₀ i E
  have hz:∀ f:OriginalRealCompactTest,
      (actualFaithfulPointMultiplet Z.fields K A).smear f (!Z.fields.parity i)
        (actualFaithfulLabel Z K A i)=0:=by
    intro f
    rw [actualFaithfulLabel_real]
    cases Z.fields.parity i <;> simp
  have ha:=C.absent hz E
  change C.full (actualFaithfulLabel Z K A i) E = _
  rw [C.split]
  cases h:Z.fields.parity i
  · rw [h] at hp ha
    simp only [Bool.not_false] at ha
    rw [hp,ha,add_zero]
    rfl
  · rw [h] at hp ha
    simp only [Bool.not_true] at ha
    rw [ha,hp,zero_add]
    rfl
#print axioms XuGap.actualFaithfulLabel_real
#print axioms XuGap.actualFaithfulLabel_compact
#print axioms XuGap.actualFaithfulLabel_part
#print axioms XuGap.actualFaithfulLabel_full
end XuGap
