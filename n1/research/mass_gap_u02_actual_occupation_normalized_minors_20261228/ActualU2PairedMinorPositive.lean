import XuGap.ActualU2LabeledOccupationPolynomial
import XuGap.ActualU2QuaternionicDetPositive
namespace XuGap.ActualU2PairedMinorPositive
noncomputable section
open scoped Matrix BigOperators ComplexOrder
open ActualU2PairPfStandard ActualU2QuaternionicMatrixAlgebra ActualU2QuaternionicDetPositive ActualU2QuaternionicRowDilation
open ActualU2GramPfWedgeExpansion ActualU2GramPfLabeled ActualU2LabeledOccupationPolynomial ActualU2SquareCoefficient
open MvPolynomial
variable {r s:ℕ}
def pairedSelect (W:QRows s r) (f:Fin r→Fin s):QMat r :=
  W.submatrix (fun i=>(f i.1,i.2)) id
theorem pairedSelect_leftJ (W:QRows s r) (f:Fin r→Fin s):
    (Jstd s*W).submatrix (fun i:PairIndex r=>(f i.1,i.2)) id=Jstd r*(pairedSelect W f) := by
  ext i j
  rcases i with ⟨a,b⟩
  fin_cases b <;> simp [pairedSelect,Jstd,pairMatrix,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
theorem pairedSelect_rightJ (W:QRows s r) (f:Fin r→Fin s):
    (W*Jstd r).submatrix (fun i:PairIndex r=>(f i.1,i.2)) id=pairedSelect W f*Jstd r := by
  ext i j
  rfl
theorem pairedSelect_quaternionic (W:QRows s r) (h:qRect W=W) (f:Fin r→Fin s):
    qTransform (pairedSelect W f)=pairedSelect W f := by
  have hh:=congrArg (fun A:QRows s r=>A.submatrix (fun i:PairIndex r=>(f i.1,i.2)) id) (rect_quaternion_relation W h)
  change (W*Jstd r).submatrix (fun i:PairIndex r=>(f i.1,i.2)) id=
    (Jstd s*W.map star).submatrix (fun i:PairIndex r=>(f i.1,i.2)) id at hh
  rw [pairedSelect_rightJ,pairedSelect_leftJ] at hh
  have he:pairedSelect (W.map star) f=(pairedSelect W f).map star := rfl
  rw [he] at hh
  unfold qTransform
  rw [←hh,Matrix.mul_assoc, Jstd_unitary_right,Matrix.mul_one]
theorem selectedRows_determinant (W:QRows s r) (f:Fin r→Fin s):
    (selectedRows W f).det=star (pairedSelect W f).det := by
  let e:PairIndex r≃Fin (r*2):=finProdFinEquiv
  have he:selectedRows W f=Matrix.reindex e e ((pairedSelect W f).map star) := by
    ext i j
    rfl
  rw [he,Matrix.det_reindex_self]
  exact ((starRingEnd ℂ).map_det _).symm
theorem selectedRows_det_nonnegative (W:QRows s r) (h:qRect W=W) (f:Fin r→Fin s):
    0≤(selectedRows W f).det := by
  rw [selectedRows_determinant]
  have hp:=Complex.nonneg_iff.mp (quaternionic_det_nonnegative _ (pairedSelect_quaternionic W h f))
  rw [Complex.nonneg_iff]
  simpa [hp.2.symm] using hp.1
theorem occupationPoly_nonnegative_coeff (W:QRows s r) (h:qRect W=W) (e:Fin s→₀ℕ):
    0≤coeff e (occupationPoly W) := by
  unfold occupationPoly
  rw [coeff_C_mul]
  apply mul_nonneg
  · rw [Complex.nonneg_iff]
    simp
  · simp only [coeff_sum,coeff_monomial]
    apply Finset.sum_nonneg
    intro f _
    split_ifs
    · exact selectedRows_det_nonnegative W h f
    · exact le_rfl
#print axioms pairedSelect_leftJ
#print axioms pairedSelect_rightJ
#print axioms pairedSelect_quaternionic
#print axioms selectedRows_determinant
#print axioms selectedRows_det_nonnegative
#print axioms occupationPoly_nonnegative_coeff
end
end XuGap.ActualU2PairedMinorPositive
