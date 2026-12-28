import XuGap.TranslationWaves
import Mathlib.MeasureTheory.Integral.Bochner.Basic
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (S : JointSpectrum H) (A : H →L[ℂ] H)
def actualSpatialMatrix (x : H) (z : FourMomentum) : ℂ :=
  ⟪S.U (-z) x,A (S.U (-z) x)⟫_ℂ

theorem actualSpatialMatrix_bound (x : H) (z : FourMomentum) :
    ‖actualSpatialMatrix S A x z‖ ≤ ‖A‖*‖x‖^2 := by
  let v := S.U (-z) x
  have hv : ‖v‖=‖x‖ := S.unitary _ _
  change ‖⟪v,A v⟫_ℂ‖ ≤ _
  calc
    _ ≤ ‖v‖*‖A v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖*(‖A‖*‖v‖) := mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)
    _ = _ := by rw [hv]; ring

theorem actualSpatialMatrix_integrable (μ : Measure FourMomentum) [IsProbabilityMeasure μ]
    (x : H) : Integrable (actualSpatialMatrix S A x) μ := by
  have hc : Continuous (fun z : FourMomentum => S.U (-z) x) :=
    (S.U_strong x).comp continuous_neg
  exact (integrable_const (‖A‖*‖x‖^2)).mono'
    (hc.inner (A.continuous.comp hc)).aestronglyMeasurable
    (Eventually.of_forall (actualSpatialMatrix_bound S A x))

theorem actualSpatialMatrix_diff (x y : H) (z : FourMomentum) :
    ‖actualSpatialMatrix S A x z-actualSpatialMatrix S A y z‖ ≤
      ‖A‖*(‖x‖+‖y‖)*‖x-y‖ := by
  let u := S.U (-z) x
  let v := S.U (-z) y
  have hu : ‖u‖=‖x‖ := S.unitary _ _
  have hv : ‖v‖=‖y‖ := S.unitary _ _
  have hd : ‖u-v‖=‖x-y‖ := by dsimp [u,v]; rw [← map_sub,S.unitary]
  change ‖⟪u,A u⟫_ℂ-⟪v,A v⟫_ℂ‖ ≤ _
  have he : ⟪u,A u⟫_ℂ-⟪v,A v⟫_ℂ =
      ⟪u-v,A u⟫_ℂ+⟪v,A (u-v)⟫_ℂ := by
    rw [inner_sub_left,map_sub,inner_sub_right]; abel
  rw [he]
  calc
    _ ≤ ‖⟪u-v,A u⟫_ℂ‖+‖⟪v,A (u-v)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖u-v‖*(‖A‖*‖u‖)+‖v‖*(‖A‖*‖u-v‖) := add_le_add
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (A.le_opNorm u) (norm_nonneg _)))
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (A.le_opNorm (u-v)) (norm_nonneg _)))
    _ = _ := by rw [hu,hv,hd]; ring

def actualSpatialQuadratic (μ : Measure FourMomentum) (x : H) : ℂ :=
  ∫ z, actualSpatialMatrix S A x z ∂μ

theorem actualSpatialQuadratic_diff (μ : Measure FourMomentum) [IsProbabilityMeasure μ]
    (x y : H) :
    ‖actualSpatialQuadratic S A μ x-actualSpatialQuadratic S A μ y‖ ≤
      ‖A‖*(‖x‖+‖y‖)*‖x-y‖ := by
  unfold actualSpatialQuadratic
  rw [← integral_sub (actualSpatialMatrix_integrable S A μ x)
    (actualSpatialMatrix_integrable S A μ y)]
  refine (norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall
    (actualSpatialMatrix_diff S A x y))).trans_eq ?_
  simp

theorem actualSpatialQuadratic_cont (μ : Measure FourMomentum) [IsProbabilityMeasure μ] :
    Continuous (actualSpatialQuadratic S A μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hh : Tendsto (fun y : H => ‖A‖*(‖y‖+‖x‖)*‖y-x‖) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y : H => ‖A‖*(‖y‖+‖x‖)*‖y-x‖) := by fun_prop
    simpa using hc.tendsto x
  exact squeeze_zero (fun _ => norm_nonneg _) (fun y => actualSpatialQuadratic_diff S A μ y x) hh

#print axioms XuGap.actualSpatialMatrix_bound
#print axioms XuGap.actualSpatialMatrix_integrable
#print axioms XuGap.actualSpatialMatrix_diff
#print axioms XuGap.actualSpatialQuadratic_diff
#print axioms XuGap.actualSpatialQuadratic_cont
end XuGap
