import ConeFields

/-! # The fixed infinitesimal rotation of every incoming curve -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric
open scoped ENNReal

variable {w u : Momentum} {s : ℝ}

/-- A fixed infinitesimal rotation acting on the direction. -/
def cone_generator (w u x : Momentum) : Momentum :=
  ⟪w,x⟫_ℝ • u - ⟪u,x⟫_ℝ • w

def cone_speed (w u : Momentum) (s : ℝ) := (‖cone_point w s u‖^2)⁻¹

theorem cone_nonzero (hw : ‖w‖ = 1) (h₀ : w 0 = 0) (hu : 0 < u 0)
    (hs : s ∈ Icc (0:ℝ) 1) : cone_point w s u ≠ 0 := by
  rcases eq_or_lt_of_le hs.1 with rfl | a
  · simpa [cone_point] using norm_ne_zero_iff.mp (show ‖w‖ ≠ 0 by rw [hw]; norm_num)
  intro h
  have v := (cone_upper h₀ hu ⟨a,hs.2⟩).1
  simp [cone_direction,radial,h] at v

theorem cone_speed_smooth (hw : ‖w‖ = 1) (h₀ : w 0 = 0) (hu : 0 < u 0)
    (hs : s ∈ Icc (0:ℝ) 1) (n : ℕ) :
    ContDiffAt ℝ n (cone_speed w u) s := by
  have nz := cone_nonzero hw h₀ hu hs
  have f : ContDiffAt ℝ n (fun t => cone_point w t u) s := by
    unfold cone_point
    exact (((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)).contDiffAt
  exact ((f.norm ℝ nz).pow 2).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr nz))

theorem cone_tangent (w u : Momentum) (s : ℝ) :
    ‖cone_point w s u‖^2 • (u-w) - ⟪cone_point w s u,u-w⟫_ℝ • cone_point w s u =
      cone_generator w u (cone_point w s u) := by
  rw [← real_inner_self_eq_norm_sq,cone_generator,
    real_inner_comm (u-w) (cone_point w s u)]
  simp only [cone_point,inner_add_left,inner_sub_left,real_inner_smul_left]
  module

theorem cone_tangent_radial {x : Momentum} (hx : x ≠ 0) (w u : Momentum)
    (h : ‖x‖^2 • (u-w) - ⟪x,u-w⟫_ℝ • x = cone_generator w u x) :
    ‖x‖⁻¹ • (u-w) + (-(⟪x,u-w⟫_ℝ / ‖x‖) / ‖x‖^2) • x =
      (‖x‖^2)⁻¹ • cone_generator w u (radial x) := by
  have p : cone_generator w u (radial x) = ‖x‖⁻¹ • cone_generator w u x := by
    simp only [cone_generator,radial,real_inner_smul_right,smul_sub,smul_smul]
  have k := norm_ne_zero_iff.mpr hx
  have a : (‖x‖^2)⁻¹ * ‖x‖⁻¹ * ‖x‖^2 = ‖x‖⁻¹ := by field_simp
  have b : -(⟪x,u-w⟫_ℝ / ‖x‖) / ‖x‖^2 =
      -((‖x‖^2)⁻¹ * ‖x‖⁻¹ * ⟪x,u-w⟫_ℝ) := by ring
  rw [p,← h,smul_smul,smul_sub ((‖x‖^2)⁻¹ * ‖x‖⁻¹),smul_smul,smul_smul,a,b,
    neg_smul,← sub_eq_add_neg]

theorem cone_velocity (hw : ‖w‖ = 1) (h₀ : w 0 = 0) (hu : 0 < u 0)
    (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun t => cone_direction w t u)
      (cone_speed w u s • cone_generator w u (cone_direction w s u)) s := by
  have nz := cone_nonzero hw h₀ hu hs
  have z := norm_ne_zero_iff.mpr nz
  have d : HasDerivAt (fun t => cone_point w t u) (u-w) s := by
    have p := (((hasDerivAt_id' s).const_sub 1).smul_const w).add
      ((hasDerivAt_id' s).smul_const u)
    simpa only [cone_point,neg_smul,one_smul,sub_eq_neg_add] using p
  have e : HasDerivAt (fun t => ‖cone_point w t u‖)
      (⟪cone_point w s u,u-w⟫_ℝ / ‖cone_point w s u‖) s := by
    have v := d.norm_sq.sqrt (pow_ne_zero _ z)
    simp only [Real.sqrt_sq (norm_nonneg _)] at v
    convert v using 1
    field_simp
    ring
  rw [cone_speed,cone_direction,← cone_tangent_radial nz w u (cone_tangent w u s)]
  exact (e.inv z).smul d

#print axioms XuGap.EnergyUnits.cone_nonzero
#print axioms XuGap.EnergyUnits.cone_speed_smooth
#print axioms XuGap.EnergyUnits.cone_tangent
#print axioms XuGap.EnergyUnits.cone_tangent_radial
#print axioms XuGap.EnergyUnits.cone_velocity

end EnergyUnits
end XuGap
