import XuGap.OriginalU06ActualPVMHeat851
namespace XuGap.NativeSchwartz
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι) (M:ι→OriginalU06HeatFamily851 S)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
include hM in
theorem originalU06PhysicalPointRead851 (i:ι) (x:Momentum) (u v:S.resolution.smooth):
    originalU06Read851 (M i) x u v=(F.form i).read x u v:=by
  apply actualDiagonalCompact_equal _ _ (originalU06Read_cont851 (M i) u v) ((F.form i).continuous u v) _ _ x
  · intro f hf
    have ha:=originalU06ActualSmear_sample851 (M i) f u v
    have hb:=F.sample i f hf u v
    rw [hM] at hb
    exact ha.symm.trans hb
  · intro f hf
    refine ⟨originalU11PointRead_integrable851 S (M i) f u v,?_⟩
    let c:=4*(F.form i).C*S.resolution.pieces.p ((F.form i).m+2) u*
        S.resolution.pieces.p ((F.form i).m+2) v
    have hc:0≤c:=by unfold c; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (F.form i).nonneg) (apply_nonneg _ _)) (apply_nonneg _ _)
    have h:Integrable (fun x:Momentum=>c*‖f x‖):=f.integrable.norm.const_mul c
    apply h.mono' (f.continuous.mul ((F.form i).continuous u v)).aestronglyMeasurable
    filter_upwards with x
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left ((F.form i).bound x u v) (norm_nonneg _)).trans_eq (by unfold c;ring)

include hM in
theorem originalU06PhysicalHeatAdjoint851 (i:ι) (t:ℝ) (ht:0<t):
    star ((M i).matrix t)=(M (F.conjugate i)).matrix t :=by
  rw [ContinuousLinearMap.star_eq_adjoint]
  ext v
  apply ext_inner_right ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h : ⟪u,(M (F.conjugate i)).matrix t v⟫_ℂ=conj ⟪v,(M i).matrix t u⟫_ℂ :=by
    rw [←originalU06Origin_heat851 (M (F.conjugate i)) ht u v,
        ←originalU06Origin_heat851 (M i) ht v u,
        ←originalU06Read_zero851 (M i),←originalU06Read_zero851 (M (F.conjugate i)),
        originalU06PhysicalPointRead851 F M hM,originalU06PhysicalPointRead851 F M hM,F.adjoint]
    rfl
  calc
    _ = conj (conj ⟪v,(M i).matrix t u⟫_ℂ) := by simp
    _ = conj ⟪u,(M (F.conjugate i)).matrix t v⟫_ℂ := congrArg (starRingEnd ℂ) h.symm
    _ = _ := inner_conj_symm _ _
#print axioms originalU06PhysicalPointRead851
#print axioms originalU06PhysicalHeatAdjoint851
end
end XuGap.NativeSchwartz
