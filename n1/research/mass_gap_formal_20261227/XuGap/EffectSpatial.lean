import XuGap.EffectPair

/-!
# Removing the spatial mollifier before estimating the measurement
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {F G : Module.End ℂ D} {t : ℝ}
variable {R W Γ : H →L[ℂ] H}
variable [CompleteSpace H] {M : StarSubalgebra ℂ (H →L[ℂ] H)}
variable {V A : H →L[ℂ] H} {Ω z v : H} {c : ℝ}

/-- The pair consists of the field on the given smooth vector
and the adjoint on the vacuum. Only genuine spacetime smears must
be affiliated with the local algebra in this definition. -/
def SpatialValues (M : StarSubalgebra ℂ (H →L[ℂ] H)) (v Ω : H) (w : H × H) : Prop :=
  ∃ (U : Spatial → H × H) (s : ℝ), 0 < s ∧ Continuous U ∧ U 0 = w ∧
    ∀ b : ContDiffBump (0:Spatial), b.rOut < s →
      (∫ y, b.normed volume y • U y) ∈ localValues M v Ω

theorem SpatialValues.fixed {w : H × H} (h : w ∈ localValues M v Ω) :
    SpatialValues M v Ω w := by
  refine ⟨fun _ => w,1,zero_lt_one,continuous_const,rfl,fun b _ => ?_⟩
  rw [b.integral_normed_smul]
  exact h

theorem SpatialValues.limit {w : H × H} (h : SpatialValues M v Ω w) :
    w ∈ closure (localValues M v Ω) := by
  obtain ⟨U,s,hs,hu,rfl,ha⟩ := h
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨δ,hd,hh⟩ := Metric.continuousAt_iff.mp (show ContinuousAt U 0 from hu.continuousAt)
    (ε/2) (by positivity)
  let b : ContDiffBump (0:Spatial) :=
    ⟨min δ s / 4,min δ s / 2,by positivity,by linarith [show 0 < min δ s by positivity]⟩
  have hb : b.rOut < s := by
    change min δ s / 2 < s
    linarith [min_le_right δ s]
  have hb' : b.rOut ≤ δ := by
    change min δ s / 2 ≤ δ
    linarith [min_le_left δ s]
  refine ⟨_,ha b hb,?_⟩
  rw [dist_comm,dist_eq_norm]
  have hi (V : Spatial → H × H) (hV : Continuous V) :
      Integrable (fun y => b.normed volume y • V y) :=
    (b.continuous_normed.smul hV).integrable_of_hasCompactSupport
      (b.hasCompactSupport_normed.smul_right)
  have e : (∫ y, b.normed volume y • U y) - U 0 = ∫ y, b.normed volume y • (U y - U 0) := by
    simp_rw [smul_sub]
    rw [integral_sub (hi _ hu) (hi _ continuous_const),b.integral_normed_smul]
  rw [e]
  have k : (∫ y, b.normed volume y * (ε/2)) < ε := by
    rw [integral_mul_const,b.integral_normed,one_mul]; linarith
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (b.integrable_normed.mul_const _) ?_) k
  filter_upwards with y
  by_cases hy : b.normed volume y = 0
  · simp [hy]
  have hu' : y ∈ Function.support (b.normed volume) := hy
  rw [b.support_normed_eq,Metric.mem_ball] at hu'
  rw [norm_smul,Real.norm_of_nonneg (b.nonneg_normed _),← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (hh (hu'.trans_le hb')).le (b.nonneg_normed _)

theorem spatial_column (h : ∀ x : H, SpatialValues M (V x) Ω (A x,z)) :
    LocalColumn M V Ω A z :=
  fun x => (h x).limit

#print axioms XuGap.SpatialValues.fixed
#print axioms XuGap.SpatialValues.limit
#print axioms XuGap.spatial_column

end XuGap
