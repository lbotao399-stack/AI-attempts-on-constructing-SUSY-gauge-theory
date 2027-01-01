import ActualChronologicalPhysicalHeldChart432

/-! The original actual used marginal precision consumes positivity
of its literal selected used covariance itself. No full covariance
PD hypothesis is necessary for this algebraic block receiver.
Existence of the original full Gaussian law remains separate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 Matrix
open scoped Matrix BigOperators
variable {I G R:Type*}[Fintype I][DecidableEq I][DecidableEq G][Fintype R]

theorem actualFirstUsedCovariancePDPrecision432
    (w:Windows I G)(A:Rows G R)(U:Finset I)(y:ℝ)(hy:0<y)
    (hC:((actualUsedCoordinateWindow w U).cov A).PosDef):
    let C:=(actualUsedCoordinateWindow w U).cov A
    let Q:=actualHeldLocalPrecision w A U y
    C.PosDef ∧ Q.PosDef ∧ (y•Q)*C=1:=by
  intro C Q
  have hPrec:Q.PosDef:=hC.inv.smul (inv_pos.mpr hy)
  refine ⟨hC,hPrec,?_⟩
  change (y • (y⁻¹ • C⁻¹))*C=1
  rw [smul_smul,mul_inv_cancel₀ hy.ne',one_smul]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstUsedCovariancePDPrecision432
