import ActualChronologicalPhysicalHeldChart432
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Actual original selected fixed-tag row/column windows.
Borel registration of the true mean, symmetrized covariance
and one principal used precision. Actual full-row coefficients
and offsets are the primitive Borel receipts; each window
uses its own Gram and true frozen diagonal completion. -/
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {Z:Type}[MeasurableSpace Z]

theorem actualRealDet_measurable432 {K:Type}[Fintype K][DecidableEq K]
    (F:Z→Matrix K K ℝ)(hF:∀i j,Measurable (fun z=>F z i j)):
    Measurable (fun z=>(F z).det):=by
  simp_rw [Matrix.det_apply]
  apply Finset.measurable_sum
  intro σ _
  exact measurable_const.smul (Finset.measurable_prod _ (fun i _=>hF (σ i) i))

theorem actualRealAdjugateEntry_measurable432 {K:Type}[Fintype K][DecidableEq K]
    (F:Z→Matrix K K ℝ)(hF:∀i j,Measurable (fun z=>F z i j))(i j:K):
    Measurable (fun z=>(F z).adjugate i j):=by
  simp_rw [Matrix.adjugate_apply,Matrix.cramer_apply]
  apply actualRealDet_measurable432
  intro a b
  by_cases hb:b=i
  · simp [Matrix.updateCol,hb];exact measurable_const
  · simpa [Matrix.updateCol,hb] using hF a b

theorem actualRealInverseEntry_measurable432 {K:Type}[Fintype K][DecidableEq K]
    (F:Z→Matrix K K ℝ)(hF:∀i j,Measurable (fun z=>F z i j))(i j:K):
    Measurable (fun z=>(F z)⁻¹ i j):=by
  simp_rw [Matrix.nonsing_inv_apply,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact (actualRealDet_measurable432 F hF).inv.mul
    (actualRealAdjugateEntry_measurable432 F hF i j)

variable {I G R:Type}[Fintype I][DecidableEq I][DecidableEq G][Fintype R]
variable (w:Windows I G)(A:Z→Rows G R)
variable (hL:∀r x,Measurable (fun z=>(A z).L r x))
variable (hf:∀r,Measurable (fun z=>(A z).f r))

theorem actualWindowCoeff_measurable432 (r:R)(x:G):
    Measurable (fun z=>w.coeff (A z) r x):=by
  by_cases hx:x∈w.active
  · simpa [Windows.coeff,hx] using hL r x
  · simp [Windows.coeff,hx];exact measurable_const

theorem actualWindowGram_measurable432 (i:I)(x y:w.patch i):
    Measurable (fun z=>w.gram (A z) i x y):=by
  simp only [Windows.gram,Matrix.of_apply]
  apply Measurable.add _ measurable_const
  apply Finset.measurable_sum
  intro r _
  exact (actualWindowCoeff_measurable432 w A hL r x).mul
    (actualWindowCoeff_measurable432 w A hL r y)

theorem actualWindowColumn_measurable432 (i:I)(x:w.patch i):
    Measurable (fun z=>w.col (A z) i x):=
  actualRealInverseEntry_measurable432 (fun z=>w.gram (A z) i)
    (actualWindowGram_measurable432 w A hL i) x (w.origin i)

theorem actualWindowEntry_measurable432 (i:I)(x:G):
    Measurable (fun z=>w.entry (A z) i x):=by
  by_cases hx:x∈w.patch i
  · simpa [Windows.entry,hx] using actualWindowColumn_measurable432 w A hL i ⟨x,hx⟩
  · simp [Windows.entry,hx];exact measurable_const

theorem actualWindowCovariance_measurable432 (i j:I):
    Measurable (fun z=>w.cov (A z) i j):=by
  simp only [Windows.cov,Matrix.of_apply]
  exact ((actualWindowEntry_measurable432 w A hL i (w.loc j)).add
    (actualWindowEntry_measurable432 w A hL j (w.loc i))).div_const 2

theorem actualWindowSource_measurable432 (i:I)(x:w.patch i):
    Measurable (fun z=>w.source (A z) i x):=by
  unfold Windows.source
  apply Finset.measurable_sum
  intro r _
  exact (actualWindowCoeff_measurable432 w A hL r x).mul (hf r)

theorem actualWindowMean_measurable432 (i:I):
    Measurable (fun z=>w.mean (A z) i):=by
  unfold Windows.mean
  apply Measurable.neg
  apply Finset.measurable_sum
  intro x _
  exact (actualWindowColumn_measurable432 w A hL i x).mul
    (actualWindowSource_measurable432 w A hL hf i x)

/-- Same physical used principal covariance, never principal
precision of a discarded set. y is the one fixed stage scale. -/
theorem actualHeldUsedPrecision_measurable432 (U:Finset I)(y:ℝ)(i j:U):
    Measurable (fun z=>actualHeldLocalPrecision w (A z) U y i j):=by
  simp only [actualHeldLocalPrecision,Matrix.smul_apply,smul_eq_mul]
  exact measurable_const.mul
    (actualRealInverseEntry_measurable432
      (fun z=>(actualUsedCoordinateWindow w U).cov (A z))
      (fun i j=>actualWindowCovariance_measurable432 w A hL i.1 j.1) i j)

end
end Step17Source.Occupied.HardTwo
