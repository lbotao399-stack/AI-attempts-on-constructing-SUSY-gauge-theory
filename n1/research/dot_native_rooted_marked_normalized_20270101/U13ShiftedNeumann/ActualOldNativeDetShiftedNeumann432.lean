import ActualOldNativeDetNeumannTrace432
/-! Exact shifted resolvent Neumann identity for true E=B*R−I,
with no covariance or arbitrary inverse substituted. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix Matrix.Norms.Operator BigOperators
variable {I:Type}[Fintype I][DecidableEq I][Nonempty I]
theorem actualOldNativeDetShiftedNeumann432
    (B R:Matrix I I ℝ)(hB:IsUnit B.det)(hE:‖B*R-1‖<1):
    HasSum (fun k:ℕ=>(-1:ℝ)^(k+1)•(R*(B*R-1)^(k+1))) (B⁻¹-R):=by
  let E:=B*R-1
  have hEn:‖-E‖<1:=by rw [norm_neg];exact hE
  have hg:=hasSum_geom_series_inverse (-E) hEn
  rw [sub_neg_eq_add,←Matrix.nonsing_inv_eq_ringInverse] at hg
  have hUnit:IsUnit (1+E):=by simpa using isUnit_one_sub_of_norm_lt_one hEn
  have hUE:IsUnit (1+E).det:=(Matrix.isUnit_iff_isUnit_det _).mp hUnit
  have hER:B*R=1+E:=by dsimp [E];abel
  have hEq:R*(1+E)⁻¹=B⁻¹:=by
    have h1:B*(R*(1+E)⁻¹)=1:=by rw [←Matrix.mul_assoc,hER,Matrix.mul_nonsing_inv _ hUE]
    calc
      _=B⁻¹*(B*(R*(1+E)⁻¹)):=by rw [Matrix.nonsing_inv_mul_cancel_left _ _ hB]
      _=_:=by rw [h1,Matrix.mul_one]
  have hS:HasSum (fun k:ℕ=>R*(-E)^k) B⁻¹:=hEq ▸ hg.mul_left R
  have hS':HasSum (fun k:ℕ=>R*(-E)^(k+1)) (B⁻¹-R):=by
    have hTail := (hasSum_nat_add_iff' 1).mpr hS
    simpa using hTail
  convert hS' using 1
  ext k
  rw [show -E=(-1:ℝ)•E by simp,smul_pow,Matrix.mul_smul]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetShiftedNeumann432
