import ActualOldHistoryLiteralCumulativeHybridBorel432
import ActualOldDressedDuhamelMonomial432

/-! Exact same actual selected numbered Duhamel generator
coefficients at a fixed structural path roster, with Borel
physical numerical variation. The true source for A1,A0 is
the paired finite literal hybrid sign and graph banks of
ActualOldHistoryLiteralCumulativeHybridBorel432. No new
matrix value or signed summation before grouping. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {F Z:Type}[Fintype F][DecidableEq F][LinearOrder F][MeasurableSpace Z]
variable (A0:PathMatrix F F)
variable (coeff:Z→∀i j,A0.Path i j→ℂ)
variable (hc:∀i j p,Measurable(fun z=>coeff z i j p))

def actualOldBorelDuhamelPathAt432(z:Z):PathMatrix F F:=
  {A0 with coef:=coeff z}

/-- Both CAR branches retain the literal J, original term
orientation and matched physical intermediate old slot. -/
theorem actualOldBorelRotationQuadMeasurable432
    (J:Matrix F F ℂ)(p:ActualOldSameBareQuadPath432 A0):
    Measurable(fun z=>actualOldSameBareQuadCoeff432 J
      (A:=actualOldBorelDuhamelPathAt432 A0 coeff z) p):=by
  unfold actualOldSameBareQuadCoeff432 actualOldBorelDuhamelPathAt432
  by_cases hp:p.term.1=true
  · simp only [hp,if_true]
    exact measurable_const.mul ((hc _ _ _).mul measurable_const).star
  · simp only [hp,if_false]
    exact measurable_const.mul ((hc _ _ _).mul measurable_const)

theorem actualOldBorelRotationAdStepMeasurable432
    (J:Matrix F F ℂ)(out input:SignedSlot F)(p:ActualOldSameBareAdStep432 A0):
    Measurable(fun z=>actualOldSameBareAdStepCoeff432 J out input
      (A:=actualOldBorelDuhamelPathAt432 A0 coeff z) p):=by
  unfold actualOldSameBareAdStepCoeff432
  exact (actualOldBorelRotationQuadMeasurable432 A0 coeff hc J p.quad).mul measurable_const

theorem actualOldBorelRotationAdExpMeasurable432
    (J:Matrix F F ℂ)(out input:SignedSlot F)(p:ActualOldSameBareAdExpPath432 A0):
    Measurable(fun z=>actualOldSameBareAdExpCoeff432 J out input
      (A:=actualOldBorelDuhamelPathAt432 A0 coeff z) p 1):=by
  unfold actualOldSameBareAdExpCoeff432
  split
  · apply measurable_const.mul
    exact Finset.measurable_prod _ (fun i _=>actualOldBorelRotationAdStepMeasurable432
      A0 coeff hc J (p.slots i.castSucc) (p.slots i.succ) (p.steps i))
  · exact measurable_const

theorem actualOldBorelNumberAdStepMeasurable432
    (out input:SignedSlot F)(p:ActualOldNumberAdStep432 A0):
    Measurable(fun z=>actualOldNumberAdStepCoeff432 out input
      (A:=actualOldBorelDuhamelPathAt432 A0 coeff z) p):=by
  unfold actualOldNumberAdStepCoeff432 actualOldNumberQuadCoeff432 actualOldBorelDuhamelPathAt432
  exact (hc _ _ _).mul measurable_const

theorem actualOldBorelNumberAdExpMeasurable432
    (out input:SignedSlot F)(p:ActualOldNumberAdExpPath432 A0):
    Measurable(fun z=>actualOldNumberAdExpCoeff432 out input
      (A:=actualOldBorelDuhamelPathAt432 A0 coeff z) p 1):=by
  unfold actualOldNumberAdExpCoeff432
  split
  · apply measurable_const.mul
    exact Finset.measurable_prod _ (fun i _=>actualOldBorelNumberAdStepMeasurable432
      A0 coeff hc (p.slots i.castSucc) (p.slots i.succ) (p.steps i))
  · exact measurable_const

variable (B0:PathMatrix F F)(old:Z→∀i j,B0.Path i j→ℂ)
variable (ho:∀i j p,Measurable(fun z=>old z i j p))
variable (shape:∀i j,A0.Path i j≃B0.Path i j)

theorem actualOldBorelRotationDuhamelMeasurable432(J:Matrix F F ℂ)(p:ActualOldSameBareDuhamelPath432 A0):
    Measurable(fun z=>actualOldSameBareDuhamelCoeff432
      (actualOldBorelDuhamelPathAt432 A0 coeff z) (actualOldBorelDuhamelPathAt432 B0 old z)
      shape J p 1):=by
  unfold actualOldSameBareDuhamelCoeff432 actualOldSameBareQuadDelta432
  exact (((actualOldBorelRotationQuadMeasurable432 A0 coeff hc J p.delta).sub
      (actualOldBorelRotationQuadMeasurable432 B0 old ho J
        (actualOldSameBareQuadRelabel432 A0 B0 shape p.delta))).mul
    (actualOldBorelRotationAdExpMeasurable432 A0 coeff hc J _ _ p.adL)).mul
    (actualOldBorelRotationAdExpMeasurable432 A0 coeff hc J _ _ p.adR)

theorem actualOldBorelNumberDuhamelMeasurable432(p:ActualOldNumberDuhamelPath432 A0):
    Measurable(fun z=>actualOldNumberDuhamelCoeff432
      (A1:=actualOldBorelDuhamelPathAt432 A0 coeff z)
      (A0:=actualOldBorelDuhamelPathAt432 B0 old z) shape p 1):=by
  unfold actualOldNumberDuhamelCoeff432 actualOldNumberQuadCoeff432 actualOldBorelDuhamelPathAt432
  exact (((hc _ _ _).sub (ho _ _ _)).mul
    (actualOldBorelNumberAdExpMeasurable432 A0 coeff hc _ _ p.adL)).mul
    (actualOldBorelNumberAdExpMeasurable432 A0 coeff hc _ _ p.adR)

end
end Step17Source.Occupied.Marked
