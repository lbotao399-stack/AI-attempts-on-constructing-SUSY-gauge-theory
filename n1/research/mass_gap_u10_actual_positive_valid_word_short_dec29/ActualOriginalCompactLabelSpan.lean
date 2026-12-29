import XuGap.OriginalU06PhysicalBasisLinear851
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace BigOperators
namespace XuGap.NativeSchwartz
variable {H ι J:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι) (M:ι→OriginalU06HeatFamily851 S) (b:J→ι)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (hLin:∀ i,∃ A:Finset J,∃ c:J→ℂ,∀ u v:S.resolution.smooth,
    (F.form i).read 0 u v=∑ j∈A,c j*(F.form (b j)).read 0 u v)
include hM hLin in
/-- Literal original physical field-label basis at the origin
extends to every point by the same origin read and translation,
then to every compact smear by the actual point sample. -/
theorem actualOriginalCompactLabelSpan (i:ι) (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ)):
    ∃ A:Finset J,∃ c:J→ℂ,(F.smear i f).act=∑ j∈A,c j•(F.smear (b j) f).act:=by
  obtain ⟨A,c,he⟩:=hLin i
  have hPoint(x:Momentum)(u v:S.resolution.smooth):
      (F.form i).read x u v=∑ j∈A,c j*(F.form (b j)).read x u v:=by
    have h(z:ι):(F.form z).read x u v=
        (F.form z).read 0 (S.translate (-x) u) (S.translate (-x) v):=by
      rw [←originalU06PhysicalPointRead851 F M hM,←originalU06PhysicalPointRead851 F M hM,
        originalU06Read_zero851]
      rfl
    simp_rw [h]
    exact he _ _
  refine ⟨A,c,?_⟩
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply S.resolution.dense.eq_zero_of_inner_right (𝕜:=ℂ)
  intro u
  change ⟪(u:H),((F.smear i f).act v:H)-((∑ j∈A,c j•(F.smear (b j) f).act) v:S.resolution.smooth)⟫_ℂ=0
  rw [inner_sub_right,sub_eq_zero,F.sample i f hf]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul,inner_sum,inner_smul_right]
  have hi(j:J):Integrable (fun x:Momentum=>f x*(F.form (b j)).read x u v):=by
    simp_rw [←originalU06PhysicalPointRead851 F M hM (b j)]
    exact originalU11PointRead_integrable851 S (M (b j)) f u v
  simp_rw [F.sample _ f hf]
  simp_rw [←integral_const_mul]
  rw [←integral_finset_sum _ (fun j hj=>(hi j).const_mul (c j))]
  apply integral_congr_ae
  filter_upwards with x
  rw [hPoint,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring
#print axioms actualOriginalCompactLabelSpan
end XuGap.NativeSchwartz
