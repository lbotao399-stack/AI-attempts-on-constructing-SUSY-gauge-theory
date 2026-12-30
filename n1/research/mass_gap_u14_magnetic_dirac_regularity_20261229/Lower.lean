import Regularity.WeakSpace

/-!
# Uniform positive lower bounds on a finite-dimensional subspace
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open scoped ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {W : Submodule ℂ H} {F G : H →ₗ[ℂ] H} {J : H → H} {x y : H} {r t : ℝ}


def lowerForm (W : Submodule ℂ H) (F : H →ₗ[ℂ] H) (r : ℝ) : Prop :=
  ∀ x ∈ W, r * ‖x‖^2 ≤ (⟪x,F x⟫_ℂ).re

theorem diagonal_scale (F : H →ₗ[ℂ] H) (x : H) (t : ℝ) :
    (⟪(t:ℂ) • x,F ((t:ℂ) • x)⟫_ℂ).re = t^2 * (⟪x,F x⟫_ℂ).re := by
  rw [map_smul,inner_smul_right,inner_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,sq,mul_assoc]

theorem uniform_positive (W : Submodule ℂ H) [FiniteDimensional ℂ W] (F : H →ₗ[ℂ] H)
    (c : Continuous F) (p : ∀ x ∈ W, x ≠ 0 → 0 < (⟪x,F x⟫_ℂ).re) :
    ∃ r : ℝ, 0 < r ∧ lowerForm W F r := by
  letI := FiniteDimensional.proper ℂ W
  let f : W → ℝ := fun z => (⟪z.val,F z.val⟫_ℂ).re
  have cf : Continuous f := Complex.continuous_re.comp
    (continuous_subtype_val.inner (𝕜:=ℂ) (c.comp continuous_subtype_val))
  obtain ⟨r,b,h⟩ := (isCompact_sphere (0:W) 1).exists_forall_le' cf.continuousOn
    (a:=(0:ℝ)) (by
      intro z hz
      apply p _ z.property
      intro e
      have h : z = 0 := Subtype.ext e
      simp [h,Metric.mem_sphere] at hz)
  refine ⟨r,b,?_⟩
  intro z hz
  by_cases e : z = 0
  · simp [e]
  let w : W := ⟨z,hz⟩
  let u : W := ((‖z‖:ℂ))⁻¹ • w
  have hn : u ∈ Metric.sphere (0:W) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜:=ℂ) (x:=w) (fun k => e (congrArg Subtype.val k))
  have a : (‖z‖:ℂ) • u.val = z := smul_inv_smul₀
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr e)) z
  calc
    r * ‖z‖^2 ≤ f u * ‖z‖^2 := mul_le_mul_of_nonneg_right (h u hn) (sq_nonneg _)
    _ = (⟪z,F z⟫_ℂ).re := by
      dsimp only [f]
      rw [mul_comm,←diagonal_scale,a]

#print axioms XuGap.MagneticGrid.Regularity.lowerForm
#print axioms XuGap.MagneticGrid.Regularity.diagonal_scale
#print axioms XuGap.MagneticGrid.Regularity.uniform_positive

end XuGap.MagneticGrid.Regularity
