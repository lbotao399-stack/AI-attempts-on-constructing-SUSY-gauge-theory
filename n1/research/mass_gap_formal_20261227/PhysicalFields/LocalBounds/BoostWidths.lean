import LocalBounds.BoxColumns

/-!
# A single frame and transfer majorant at all scales

The support radius of the actual divided test is bounded before the
boost. The spatial multiplier then equals one on that whole support.
-/
noncomputable section
open MeasureTheory Set Topology Filter Real
open scoped InnerProductSpace ENNReal ComplexConjugate SchwartzMap FourierTransform
namespace XuGap
open Compose Continuum Spectral
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 4700

variable {R : Spatial ≃ₗᵢ[ℝ] Spatial} {n : Spatial} {e C ρ : ℝ}
open UniformGradient

def Compose.boostWidths (e b : ℝ) (i : Fin 3) : ℝ := if i = 2 then b else e*b

theorem Compose.boost_widths_pos (he : 0 < e) (hC : 0 < C) :
    ∀ i, 0 < boostWidths e C i := by
  intro i
  unfold boostWidths
  split <;> positivity

theorem Compose.boost_volume (he : 0 < e) (hC : 0 < C) (hρ : 0 < ρ) :
    let d := boostWidths e (C*ρ)
    √(d 0 * d 1 * d 2) = (C*√C) * e * (ρ*√ρ) := by
  intro d
  change √(e*(C*ρ) * (e*(C*ρ)) * (C*ρ)) = _
  rw [← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity),Real.sqrt_mul hC.le]
  ring

theorem Compose.boost_covers (hR : R (EuclideanSpace.single 2 1) = n)
    (hn : ‖n‖ = 1) (he : e ∈ Ioc (0:ℝ) 1) {f : CompactTransfer}
    (bound : ∀ k, f.f k ≠ 0 → ‖k‖ ≤ e*C) :
    boxCovers (boostPlane n e (framePlane R)) (boostWidths e C) 0 f := by
  intro k hk i
  simp only [PiLp.zero_apply,sub_zero]
  refine (dual_column_bound _ k i).trans ?_
  by_cases hi : i = 2
  · subst i
    refine (mul_le_mul_of_nonneg_right (longitudinal_column hR hn he) (norm_nonneg k)).trans ?_
    simp only [boostWidths,if_true,one_div]
    exact (inv_mul_le_iff₀ he.1).mpr (bound k hk)
  rw [transverse_column hR hn he.1 i hi,one_mul,boostWidths,if_neg hi]
  exact bound k hk

theorem Compose.divided_radius {v : ℂ} (hv : v ≠ 0) {w : Momentum} (hw : ‖w‖ ≤ 1)
    (f : CompactTransfer) :
    ∃ C : ℝ, 0 < C ∧ ∀ e ρ : ℝ, 0 < e → 0 < ρ → ∀ k,
      (undo hv w (atScale f e ρ)).f k ≠ 0 → ‖k‖ ≤ e*(C*ρ) := by
  obtain ⟨M,hM⟩ := f.compact.isBounded.exists_norm_le
  refine ⟨|M|+1,by positivity,?_⟩
  intro e ρ he hρ k hk
  rw [undo_product hv hw] at hk
  have hz : (atScale f e ρ).f k ≠ 0 := left_ne_zero_of_mul hk
  have h := hM ((ratio e ρ)⁻¹ • k) (subset_closure (s := Function.support f.f) hz)
  rw [norm_smul,norm_inv,Real.norm_of_nonneg (ratio_pos _ _).le,
    inv_mul_le_iff₀ (ratio_pos e ρ),ratio_eq he hρ] at h
  refine h.trans ?_
  rw [mul_left_comm e (|M|+1),mul_comm (|M|+1)]
  exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self M]) (mul_pos he hρ).le

theorem Compose.divided_boxes {v : ℂ} (hv : v ≠ 0) {w : Momentum} (hw : ‖w‖ ≤ 1)
    (f : CompactTransfer) (hn : ‖n‖ = 1) :
    ∃ (R : Spatial →L[ℝ] Spacetime) (C : ℝ), spatialAxes R ∧ 0 < C ∧
      ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
        boxCovers (boostPlane n e R) (boostWidths e (C*ρ)) 0
          (undo hv w (atScale f e ρ)) := by
  obtain ⟨k,hk⟩ := rotate_axis n hn
  obtain ⟨C,hC,h⟩ := divided_radius hv hw f
  exact ⟨framePlane (rotate k),C,frame_plane_axes _,hC,
    fun e he ρ hρ => boost_covers hk hn he (h e ρ he.1 hρ)⟩

#print axioms XuGap.Compose.boost_widths_pos
#print axioms XuGap.Compose.boost_volume
#print axioms XuGap.Compose.boost_covers
#print axioms XuGap.Compose.divided_radius
#print axioms XuGap.Compose.divided_boxes
end XuGap
