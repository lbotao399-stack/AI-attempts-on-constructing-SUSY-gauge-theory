import XuGap.CompactProduct
import XuGap.SpatialError

/-!
# Compact spacetime tests for the lift

The scaled test in physical coordinates has the Jacobian E⁴ and the
field multiplier E⁻⁵. The spatial support, the initial time support
and the time shift each consume at most a quarter of the cone radius.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap ContDiff ENat
namespace XuGap

def spatialPart : Momentum →L[ℝ] Spatial :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (splitPosition x).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def timePart : Momentum →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => x 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem split_norm (x : Momentum) : ‖x‖ ≤ ‖timePart x‖ + ‖spatialPart x‖ := by
  have h : ‖x‖^2 = ‖timePart x‖^2 + ‖spatialPart x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,PiLp.norm_sq_eq_of_L2]
    rfl
  nlinarith [norm_nonneg x,norm_nonneg (timePart x),norm_nonneg (spatialPart x),
    mul_nonneg (norm_nonneg (timePart x)) (norm_nonneg (spatialPart x))]

def localCone (r : ℝ) : Set Momentum := {x | ‖timePart x‖ + ‖spatialPart x‖ ≤ r}

theorem localCone_closed (r : ℝ) : IsClosed (localCone r) :=
  isClosed_le (timePart.continuous.norm.add spatialPart.continuous.norm) continuous_const

def scaleProfile (e : GapScale) (b : ContDiffBump (0:Spatial)) (f : TimeTest) (t : ℝ)
    (x : Momentum) : ℂ :=
  (e:ℝ)⁻¹ • ((b.normed volume ((e:ℝ) • spatialPart x) : ℂ) * f (e * timePart x - t))

theorem scaleProfile_smooth (e : GapScale) (b : ContDiffBump (0:Spatial)) (f : TimeTest) (t : ℝ) :
    ContDiff ℝ ∞ (scaleProfile e b f t) :=
  contDiff_const.smul ((Complex.ofRealCLM.contDiff.comp
    (b.contDiff_normed.comp (contDiff_const.smul spatialPart.contDiff))).mul
    (f.smooth'.comp ((contDiff_const.mul timePart.contDiff).sub contDiff_const)))

theorem scaleProfile_support (e : GapScale) (b : ContDiffBump (0:Spatial)) (f : TimeTest)
    {r : ℝ} (hf : Function.support ⇑f ⊆ Metric.closedBall (0:ℝ) r) (t : ℝ) :
    Function.support (scaleProfile e b f t) ⊆ localCone ((b.rOut+r+‖t‖) / e) := by
  intro x hx
  have h : f (e * timePart x - t) ≠ 0 := fun h => hx (by simp [scaleProfile,h])
  have u : (e:ℝ) • spatialPart x ∈ Function.support (b.normed volume) :=
    fun h => hx (by simp [scaleProfile,h])
  have he := e.property.1
  rw [b.support_normed_eq,Metric.mem_ball,dist_zero_right,norm_smul,
    Real.norm_of_nonneg he.le] at u
  have hv := hf h
  rw [Metric.mem_closedBall,dist_zero_right] at hv
  have ht := norm_sub_norm_le ((e:ℝ) * timePart x) t
  rw [norm_mul,Real.norm_of_nonneg he.le] at ht
  apply (le_div_iff₀ he).mpr
  nlinarith

def scaledTest (e : GapScale) (b : ContDiffBump (0:Spatial)) (f : TimeTest)
    {r : ℝ} (hf : Function.support ⇑f ⊆ Metric.closedBall (0:ℝ) r) (t : ℝ) : SpaceTest where
  toFun := scaleProfile e b f t
  smooth' := scaleProfile_smooth e b f t
  decay' k n := by
    let g := scaleProfile e b f t
    have hg : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0:Momentum) ((b.rOut+r+‖t‖) / e)) (by
          intro x hx
          rw [Metric.mem_closedBall,dist_zero_right]
          exact (split_norm x).trans (scaleProfile_support e b f hf t hx))
    have hs : HasCompactSupport (fun x => ‖x‖^k * ‖iteratedFDeriv ℝ n g x‖) :=
      (hg.iteratedFDeriv (𝕜 := ℝ) n).norm.mul_left
    have hi : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤)
    obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous
      ((continuous_norm.pow k).mul ((scaleProfile_smooth e b f t).continuous_iteratedFDeriv hi).norm)
    exact ⟨C,fun x => le_trans (le_abs_self _) (hC x)⟩

theorem scaledTest_support (e : GapScale) {η : ℝ} (hη : 0 < η)
    {b : ContDiffBump (0:Spatial)} (hb : b.rOut ≤ η/4) {f : TimeTest}
    (hf : Function.support ⇑f ⊆ Metric.closedBall (0:ℝ) (η/4))
    {t : ℝ} (ht : |t| < η/4) :
    tsupport (scaledTest e b f hf t) ⊆ localCone (η / e) := by
  apply closure_minimal _ (localCone_closed _)
  intro x hx
  have hz := scaleProfile_support e b f hf t hx
  refine le_trans hz (div_le_div_of_nonneg_right ?_ e.property.1.le)
  rw [Real.norm_eq_abs]
  linarith

theorem scaledTest_compact (e : GapScale) (b : ContDiffBump (0:Spatial)) (f : TimeTest)
    {r : ℝ} (hf : Function.support ⇑f ⊆ Metric.closedBall (0:ℝ) r) (t : ℝ) :
    HasCompactSupport ⇑(scaledTest e b f hf t) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Momentum) ((b.rOut+r+‖t‖) / e)) (by
      intro x hx
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (split_norm x).trans (scaleProfile_support e b f hf t hx))

#print axioms XuGap.split_norm
#print axioms XuGap.localCone_closed
#print axioms XuGap.scaleProfile_smooth
#print axioms XuGap.scaleProfile_support
#print axioms XuGap.scaledTest_support
#print axioms XuGap.scaledTest_compact

end XuGap
