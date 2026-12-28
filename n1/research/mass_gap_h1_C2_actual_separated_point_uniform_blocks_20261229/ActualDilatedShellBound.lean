import XuGap.ActualDilatedShell
noncomputable section
open MeasureTheory
open scoped SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H) (r:ℝ) (hr:0<r)
 (F:PointForm S.resolution.pieces) (G:PointForm (actualDilatedSpectrum S r hr).resolution.pieces)
 (d:ℝ)
 (hPoint:∀ e:ℝ,physicalPoint G e 0=(↑(r^d):ℂ) • physicalPoint F (e/r) 0)
include hPoint in
theorem actualDilated_centerShell_bound {E θ C:ℝ} (hθ:0<θ) (f:𝓢(Momentum,ℂ))
    (h:‖shellRead f (r*θ) ((actualDilatedSpectrum S r hr).moving (physicalPoint G (r*E) 0) (r*E) 1)‖≤C):
    ‖shellRead f θ (S.moving (physicalPoint F E 0) E 1)‖≤r^(-d)*C:=by
  rw [actualDilated_centerShell S r hr F G _ hPoint hθ f] at h
  let A:=shellRead f θ (S.moving (physicalPoint F E 0) E 1)
  have hn:‖(↑(r^d):ℂ) • A‖=r^d*‖A‖:=by
    calc
      _=‖(↑(r^d):ℂ)‖*‖A‖:=norm_smul (↑(r^d):ℂ) A
      _=_:=by rw [Complex.norm_real,Real.norm_of_nonneg (by positivity : 0≤r^d)]
  change ‖(↑(r^d):ℂ) • A‖≤C at h
  rw [hn] at h
  change ‖A‖≤_
  have h':0<r^d:=by positivity
  apply le_of_mul_le_mul_left _ h'
  rw [←mul_assoc,←Real.rpow_add hr,add_neg_cancel,Real.rpow_zero,one_mul]
  exact h
#print axioms XuGap.actualDilated_centerShell_bound
end XuGap
