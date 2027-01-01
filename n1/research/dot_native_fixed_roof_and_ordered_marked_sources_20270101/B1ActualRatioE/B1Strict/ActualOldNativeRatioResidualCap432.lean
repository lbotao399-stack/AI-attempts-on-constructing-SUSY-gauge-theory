import ActualOldNativeSelectedCovarianceUnified432
import ActualOldNativeRatioOccurrenceCore432
/-! Actual original symmetric covariance residual E=A C−I, used
in true ratio chain; price from actual full Gram, its inverse and
physical window defect. No independent ratio inverse or norm
hypothesis on E. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRowColQuadratic851 XuGap.ActualSelectedCovarianceDerived851
open scoped Matrix BigOperators
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]
theorem actualOldNativeRatioResidualCap432
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(hA:A.PosDef)(B K ε:ℝ)
    (hB:0≤B)(hK:0≤K)(hε:0≤ε)(hAR:rowCap A B)(hAC:colCap A B)
    (hIR:rowCap A⁻¹ K)(hIC:colCap A⁻¹ K)
    (hER:rowCap (actualDefect A O 0) ε)(hEC:colCap (actualDefect A O 0) ε):
    rowCap (A*actualSymCovariance A O-1) (B*(K*ε))∧
      colCap (A*actualSymCovariance A O-1) (B*(K*ε)):=by
  let F:=A⁻¹*actualDefect A O 0
  let D:=(1/2:ℝ)•(F+Fᵀ)
  have hFR:rowCap F (K*ε):=actualAbsRowMul _ _ K ε hK hε hIR hER
  have hFC:colCap F (K*ε):=actualAbsColMul _ _ K ε hK hε hIC hEC
  have hDR:rowCap D (K*ε):=actualSymRowCap _ _ hFR hFC
  have hDC:colCap D (K*ε):=actualSymColCap _ _ hFR hFC
  have he:actualSymCovariance A O-A⁻¹=D:=actualSymErrorIdentity A hA O
  have hInv:A*A⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  have hEq:A*actualSymCovariance A O-1=A*D:=by rw [←he,Matrix.mul_sub,hInv]
  rw [hEq]
  exact ⟨actualAbsRowMul _ _ B (K*ε) hB (mul_nonneg hK hε) hAR hDR,
    actualAbsColMul _ _ B (K*ε) hB (mul_nonneg hK hε) hAC hDC⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioResidualCap432
