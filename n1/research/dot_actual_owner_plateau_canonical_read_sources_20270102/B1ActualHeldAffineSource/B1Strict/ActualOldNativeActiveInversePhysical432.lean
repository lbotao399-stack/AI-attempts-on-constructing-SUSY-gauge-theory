import ActualOldNativeActiveInverseRestriction432
import ActualOldNativeGaussianInactiveIdentity432
/-! Actual original full covariance inverse restricts to true active
covariance inverse because same original inactive identity columns.
No independent precision fit. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
 XuGap.ActualPhysicalWindowResidual851
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {I G R:Type}[Fintype I][DecidableEq I][Fintype G][DecidableEq G][Fintype R]
theorem actualOldNativeActiveInversePhysical432
    (w:Windows I G)(A:Rows G R)(O:NativeWindowRoster G)
    (hG:(fullSelectedGram w A).PosDef)(hC:(actualSymCovariance (fullSelectedGram w A) O).PosDef)
    (hO:∀i:I,O.patch (w.loc i)=w.patch i)
    (e:I≃w.active)(he:∀i:I,(e i).val=w.loc i):
    (w.cov A)⁻¹=((actualSymCovariance (fullSelectedGram w A) O)⁻¹).submatrix w.loc w.loc:=by
  let C:=actualSymCovariance (fullSelectedGram w A) O
  have hOff(i:I)(x:G)(hx:x∉w.active):C (e i).val x=0:=by
    change actualSymCovariance (fullSelectedGram w A) O (e i).val x=0
    rw [(actualOldNativeSelectedSymCovInactive432 w A hG O x hx (e i).val).2,
      Matrix.one_apply,if_neg]
    exact fun h=>hx (h ▸ (e i).property)
  have hD(i j:I):w.cov A i j=C (e i).val (e j).val:=by
    rw [actualSelectedCovSubmatrix w A O hO,Matrix.submatrix_apply,he,he]
  rw [actualOldNativeActiveInverseRestriction432 C hC w.active e hOff (w.cov A) hD]
  ext i j
  simp only [Matrix.submatrix_apply,he]
  rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveInversePhysical432
