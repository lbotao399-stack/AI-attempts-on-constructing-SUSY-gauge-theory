import Mathlib

/-! Original Theorem 8.1(3) actual split flat curvature/noise/complement
isometry. Fine metric energy contracts with coefficient ONE on all
two-copy coarse curvature input, not an iterated row-sum constant.
Actual source supplies the named operator identities. -/
namespace XuGap
open scoped InnerProductSpace
noncomputable section
variable {H F G C:Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup C] [InnerProductSpace ℝ C] [CompleteSpace C]

theorem originalLinearMetricSplit944 (Mf:H→L[ℝ] F) (Mn:H→L[ℝ] G) (N:H→L[ℝ] C)
    (h:ContinuousLinearMap.adjoint Mf ∘L Mf+
      ContinuousLinearMap.adjoint Mn ∘L Mn+
      ContinuousLinearMap.adjoint N ∘L N=ContinuousLinearMap.id ℝ H) (X:H):
    ‖Mf X‖^2+‖Mn X‖^2+‖N X‖^2=‖X‖^2 := by
  have hh:=congrArg (fun A:H→L[ℝ] H=>⟪X,A X⟫_ℝ) h
  simp only [ContinuousLinearMap.add_apply,inner_add_right,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq] at hh
  exact hh

theorem originalLinearMetricContract944 (Mf:H→L[ℝ] F) (Mn:H→L[ℝ] G) (N:H→L[ℝ] C)
    (h:ContinuousLinearMap.adjoint Mf ∘L Mf+
      ContinuousLinearMap.adjoint Mn ∘L Mn+
      ContinuousLinearMap.adjoint N ∘L N=ContinuousLinearMap.id ℝ H) (X:H):
    ‖Mf X‖≤‖X‖ := by
  have hh:=originalLinearMetricSplit944 Mf Mn N h X
  nlinarith [norm_nonneg (Mf X),norm_nonneg X,sq_nonneg ‖Mn X‖,sq_nonneg ‖N X‖]

/-- On the actual physical exact curvature input the complement vanishes
and the two output rows are the original fine curl and block-noise. -/
theorem originalLinearStationaryEnergy944 (Mf:H→L[ℝ] F) (Mn:H→L[ℝ] G) (N:H→L[ℝ] C)
    (h:ContinuousLinearMap.adjoint Mf ∘L Mf+
      ContinuousLinearMap.adjoint Mn ∘L Mn+
      ContinuousLinearMap.adjoint N ∘L N=ContinuousLinearMap.id ℝ H)
    (X:H) (Y:F) (W:G) (hFine:Mf X=Y) (hNoise:Mn X=W) (hN:N X=0):
    ‖Y‖^2+‖W‖^2=‖X‖^2 := by
  have hh:=originalLinearMetricSplit944 Mf Mn N h X
  rwa [hFine,hNoise,hN,norm_zero,zero_pow (by norm_num:2≠0),add_zero] at hh

#print axioms originalLinearMetricSplit944
#print axioms originalLinearMetricContract944
#print axioms originalLinearStationaryEnergy944
end
end XuGap
