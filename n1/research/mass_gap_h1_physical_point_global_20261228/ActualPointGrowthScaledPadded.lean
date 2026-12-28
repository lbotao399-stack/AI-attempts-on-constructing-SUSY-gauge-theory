import XuGap.ScaledField
import XuGap.RealCutoff
noncomputable section
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:PointForm S.resolution.pieces)
theorem actualPointGrowth_scaledPadded (e:ℕ→ℝ) (he:∀ n,0<e n) (he1:∀ n,e n≤1)
    {a C:ℝ} {m p:ℕ} (ha:a≤p)
    (w:FieldGrowth (fun E=>physicalPoint F E 0) a C m) :
    ∀ n j k:ℕ,‖(↑((e n)^(-a)):ℂ) • physicalPoint F (e n*(2+(j:ℝ)+k)) 0‖≤
      (C*3^(p+m))*(1+(j:ℝ)+k)^(p+m) := by
  intro n j k
  have hr:1≤(e n)⁻¹:=(one_le_inv₀ (he n)).2 (he1 n)
  have h:=w.scaled ha hr (show 0<2+(j:ℝ)+k by positivity)
  rw [div_inv_eq_mul,mul_comm (2+(j:ℝ)+k) (e n),
      Real.inv_rpow (he n).le,← Real.rpow_neg (he n).le] at h
  refine h.trans ?_
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ w.constant
  apply pow_le_pow_left₀ (by positivity)
  linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k]
#print axioms XuGap.actualPointGrowth_scaledPadded
end XuGap
