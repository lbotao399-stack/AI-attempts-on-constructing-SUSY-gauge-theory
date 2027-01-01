import ActualOldNativeIdentityCompletedDetReindex432
import ActualOldNativeGaussianInactiveIdentity432
/-! Actual selected covariance determinant via true active subtype equivalence. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
 XuGap.ActualPhysicalWindowResidual851
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {G:Type}[Fintype G][DecidableEq G]
variable {I R:Type}[Fintype I][DecidableEq I][Fintype R]
theorem actualOldNativeSelectedCovDetGeneric432
    (Win:Windows I G)(A:Rows G R)(O:NativeWindowRoster G)
    (hG:(fullSelectedGram Win A).PosDef)
    (hO:∀i:I,O.patch (Win.loc i)=Win.patch i)
    (e:I≃{x:G//x∈Win.active})(he:∀i:I,(e i).val=Win.loc i):
    (actualSymCovariance (fullSelectedGram Win A) O).det=(Win.cov A).det:=by
  exact actualOldNativeIdentityCompletedDetReindex432
    (actualSymCovariance (fullSelectedGram Win A) O) (fun x=>x∈Win.active) e
    (fun x hx y=>(actualOldNativeSelectedSymCovInactive432 Win A hG O x hx y).1) (Win.cov A)
    (fun i j=>by
      rw [actualSelectedCovSubmatrix Win A O hO,Matrix.submatrix_apply,he,he])
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedCovDetGeneric432
