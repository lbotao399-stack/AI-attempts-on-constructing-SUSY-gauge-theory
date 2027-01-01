import Step05ActualFirstMeasuredHeldChartFrozenSameSource432
import ActualHeldPhysicalFieldMeasurable432

/-! For fixed original selected geometry, tags/copy and physical
linear rows, varying frozen UF changes exactly the affine
offset and selected mean, not Gram or used covariance. This is
the same original conditional Gaussian, not independence of UF. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.Sprint19
open MeasureTheory
open scoped BigOperators Matrix
variable {I G R Z:Type*}[Fintype I][DecidableEq I][Fintype R][DecidableEq G]
  [MeasurableSpace Z]
variable (w:Windows I G)(A:Z→Rows G R)(A0:Rows G R)
variable (hL:∀z r q,(A z).L r q=A0.L r q)
variable (hf:∀r,Measurable (fun z=>(A z).f r))

include hL in
theorem actualFirstFrozenAffineCovarianceConst432(z:Z):
    w.cov (A z)=w.cov A0:=by
  have hc:∀r q,w.coeff (A z) r q=w.coeff A0 r q:=by
    intro r q
    simp [Windows.coeff,hL z]
  have hg:∀i,w.gram (A z) i=w.gram A0 i:=by
    intro i
    ext x y
    simp [Windows.gram,hc]
  ext i j
  simp [Windows.cov,Windows.entry,Windows.col,hg]

include hL hf in
theorem actualFirstFrozenAffineMeanMeasurable432(i:I):
    Measurable (fun z=>w.mean (A z) i):=by
  have hc:∀z r q,w.coeff (A z) r q=w.coeff A0 r q:=by
    intro z r q
    simp [Windows.coeff,hL z]
  have hg:∀z i,w.gram (A z) i=w.gram A0 i:=by
    intro z i
    ext x y
    simp [Windows.gram,hc]
  have he:∀z,w.mean (A z) i=
    -∑ x:w.patch i,w.col A0 i x*(∑ r,w.coeff A0 r x*(A z).f r):=by
    intro z
    simp [Windows.mean,Windows.col,Windows.source,hg,hc]
  simp_rw [he]
  apply Measurable.neg
  apply Finset.measurable_sum _
  intro x _
  apply measurable_const.mul
  apply Finset.measurable_sum _
  intro r _
  exact measurable_const.mul (hf r)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstFrozenAffineMeanMeasurable432
