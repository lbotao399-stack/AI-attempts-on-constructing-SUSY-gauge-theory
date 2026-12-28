import LocalBounds.UnitMotion
import LocalBounds.BoostWidths

/-!
# Exact change of variables for the divided physical transfer test

The dilated symbol at k is evaluated at k/r. The division multiplier
is therefore rescaled together with the probe. Its norm bound and
the common covering widths remain independent of r.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4700

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
local notation "OpH" => H →L[ℂ] H
open UniformGradient Spectral
variable {v : ℂ} {w : Momentum} {n : Spatial}

theorem Compose.unit_transfer_orbit (m : Motion s) (hr : 0 < r) (e : ℝ)
    (U : OpH) (x : Momentum) :
    transferOrbit (unitMotion m hr) e U (r⁻¹ • x) = transferOrbit m (e/r) U x := by
  unfold transferOrbit
  rw [unit_orbit,smul_comm _ r⁻¹,map_smul,smul_inv_smul₀ hr.ne']

theorem Compose.unit_operator (m : Motion s) (hr : 0 < r) (e : ℝ)
    (f : CompactTransfer) (U : OpH) :
    operatorTest (unitMotion m hr) e (dilate f r⁻¹ (inv_ne_zero hr.ne')) U =
      operatorTest m (e/r) f U := by
  have hn : |((r⁻¹) ^ Module.finrank ℝ Momentum)⁻¹| ≠ 0 :=
    abs_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (inv_ne_zero hr.ne')))
  apply smul_right_injective (H →L[ℂ] H) hn
  dsimp only
  rw [operator_integral,operator_integral,← Measure.integral_comp_smul,← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [unit_transfer_orbit,scaled_kernel,smul_assoc]

theorem Compose.unit_cover (hv : v ≠ 0) (hw : ‖w‖ ≤ 1) (f : CompactTransfer) (hn : ‖n‖ = 1) :
    ∃ (A : Spatial →L[ℝ] Spacetime) (C : ℝ), spatialAxes A ∧ 0 < C ∧
      ∀ r, ∀ hr : 0 < r, ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
        boxCovers (boostPlane n e A) (boostWidths e (C*ρ)) 0
          (dilate (undo hv w (atScale f (e/r) ρ)) r⁻¹ (inv_ne_zero hr.ne')) := by
  obtain ⟨k,hk⟩ := rotate_axis n hn
  obtain ⟨C,hC,h⟩ := divided_radius hv hw f
  refine ⟨framePlane (rotate k),C,frame_plane_axes _,hC,?_⟩
  intro r hr e he ρ hρ
  refine boost_covers hk hn he ?_
  intro p hp
  have b := h _ _ (div_pos he.1 hr) hρ (r⁻¹ • p) hp
  rw [norm_smul,norm_inv,Real.norm_of_nonneg hr.le,inv_mul_le_iff₀ hr,
    ← mul_assoc,mul_div_cancel₀ _ hr.ne'] at b
  exact b

#print axioms XuGap.Compose.unit_transfer_orbit
#print axioms XuGap.Compose.unit_operator
#print axioms XuGap.Compose.unit_cover
end XuGap
