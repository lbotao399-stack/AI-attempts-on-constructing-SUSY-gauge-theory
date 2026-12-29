import XuGap.OriginalU05ConeBandsAssemble851
import Mathlib.Analysis.InnerProductSpace.Continuous
open Filter MeasureTheory Set Metric
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
theorem originalU05ConeDenseDirections851
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (E : X → ℝ) (p : X → V)
    (n : ℕ → Metric.sphere (0:V) 1) (hd : DenseRange n)
    (hE : ∀ᵐ x ∂μ, 0 ≤ E x)
    (hdir : ∀ i, ∀ᵐ x ∂μ, |⟪(n i:V), p x⟫_ℝ| ≤ E x) :
    ∀ᵐ x ∂μ, ‖p x‖ ≤ E x := by
  filter_upwards [hE,ae_all_iff.mpr hdir] with x hx hdx
  let F := fun z : Metric.sphere (0:V) 1 => |⟪(z:V),p x⟫_ℝ|
  have hF : Continuous F := (continuous_subtype_val.inner continuous_const).abs
  have hclosed : IsClosed {z : Metric.sphere (0:V) 1 | F z ≤ E x} :=
    isClosed_le hF continuous_const
  have hsub : range n ⊆ {z : Metric.sphere (0:V) 1 | F z ≤ E x} := by
    rintro z ⟨i,rfl⟩
    exact hdx i
  have hall (z : Metric.sphere (0:V) 1) : F z ≤ E x :=
    closure_minimal hsub hclosed (hd z)
  by_cases h : p x=0
  · simpa [h] using hx
  · have hp : 0 < ‖p x‖ := norm_pos_iff.mpr h
    let z : Metric.sphere (0:V) 1 := ⟨‖p x‖⁻¹ • p x,by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']⟩
    have hval : F z = ‖p x‖ := by
      dsimp [F,z]
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
      rw [show ‖p x‖⁻¹*‖p x‖^2=‖p x‖ by field_simp; ring]
      exact abs_of_nonneg hp.le
    exact hval ▸ hall z
#print axioms originalU05ConeDenseDirections851
end XuGap.NativeSchwartz
