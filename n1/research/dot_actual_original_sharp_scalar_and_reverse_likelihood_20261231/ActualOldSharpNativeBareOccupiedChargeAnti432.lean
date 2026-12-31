import ActualOldSharpNativeOccupiedImproperPhase432

/-! Exact old bare occupied positive Wilson projection is
fixed by physical charge antiunitary J K on original
nonzero density support. This differs from improper
R_F band exchange. Physical P positivity/orthogonality
on admitted support remains existing donor. Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 ActualU2SpinReality ActualU2VacuumSign
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldPolarityFromOverlap432(U:Config n):
    polarity (wilsonH U)=chir*((2:ℂ) • overlap U-1):=by
  unfold overlap
  have he:(2:ℂ) • ((1/2:ℂ) • (1+chir*polarity (wilsonH U)))-1=
      chir*polarity (wilsonH U):=by module
  rw [he,←Matrix.mul_assoc,actual_chir_sq,Matrix.one_mul]

theorem actualOldPolarityChargeAnti432(β:ℝ)(U:Config n)(h:gaugeDensity β U≠0):
    (polarity (wilsonH U)).map star*J=J*polarity (wilsonH U):=by
  have hd:=actual_massive_conj_J β U h masslessTuning
  rw [massive_zero] at hd
  rw [actualOldPolarityFromOverlap432,Matrix.map_mul,chir_real,Matrix.map_sub,Matrix.map_smul,
    Matrix.map_one,Complex.conj_ofNat,Matrix.mul_assoc,sub_mul,smul_mul_assoc,Matrix.one_mul,hd]
  rw [←Matrix.mul_assoc chir J,chir_J_commute,Matrix.mul_assoc]
  simp [mul_sub,mul_smul_comm,Matrix.mul_one]

theorem actualOldBareOccupiedChargeAnti432(β:ℝ)(U:Config n)(h:gaugeDensity β U≠0):
    (actualOldBareOccupiedProjection432 U).map star*J=J*actualOldBareOccupiedProjection432 U:=by
  unfold actualOldBareOccupiedProjection432
  rw [Matrix.map_smul,Matrix.map_add,Matrix.map_one,Complex.conj_div,Complex.conj_one,
    Complex.conj_ofNat,smul_mul_assoc,mul_smul_comm,add_mul,Matrix.one_mul,
    actualOldPolarityChargeAnti432 β U h,mul_add,Matrix.mul_one]

end
end XuGap
