import WilsonPatch.Pressure

/-!
# The simultaneous four-dimensional and weak-coupling coefficient
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open scoped Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 Mat2 fundamental traceReal
  cutoffBump collar gaugeHaar linkMeasure plaquetteWeight)
open XuGap.ActualU1GaugeAdmissionU01 (fund_norm_one fundamental_chord_sq fund_inv fund_mul)
open XuGap.ActualU1GaugeContinuityU01 (fundamental_continuous cutoffBump_continuous)
open XuGap.ActualU2GaugeMass (collar_identity_positive)


variable {α : Type*} {l : Filter α} {n : α → ℕ} [∀ j, NeZero (n j)] {β : α → ℝ}

theorem pressure_limit (hn : Tendsto n l atTop) (hb : Tendsto β l atTop) :
    Tendsto (fun j => pressure (β j) (n j) / ((n j:ℝ)^4 * Real.log (1+β j))) l (𝓝 (9/2)) := by
  obtain ⟨c⟩ := constant_exists
  let v (j : α) := (n j:ℝ)^4
  let z (j : α) := Real.log (1+β j)
  have hv : Tendsto v l atTop :=
    (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp hn)
  have hz : Tendsto z l atTop := Real.tendsto_log_atTop.comp
    (tendsto_atTop_mono (fun j => show β j ≤ 1+β j from le_add_of_nonneg_left zero_le_one) hb)
  have xv : Tendsto (fun j => (v j)⁻¹) l (𝓝 0) := hv.inv_tendsto_atTop
  have yz : Tendsto (fun j => (z j)⁻¹) l (𝓝 0) := hz.inv_tendsto_atTop
  have low : Tendsto (fun j => (3 - 3*(v j)⁻¹)*(3/2 - Real.log 27/2*(z j)⁻¹)) l (𝓝 (9/2)) := by
    convert (tendsto_const_nhds.sub (xv.const_mul 3)).mul
      (tendsto_const_nhds.sub (yz.const_mul (Real.log 27/2))) using 1
    norm_num
  have high : Tendsto (fun j => 6*(z j)⁻¹+(3+(v j)⁻¹)*(meshCost c*(z j)⁻¹+3/2)) l (𝓝 (9/2)) := by
    convert (yz.const_mul 6).add ((tendsto_const_nhds.add xv).mul
      ((yz.const_mul (meshCost c)).add_const (3/2))) using 1
    norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [hb.eventually (eventually_ge_atTop 0),
      hz.eventually (eventually_gt_atTop 0),hv.eventually (eventually_gt_atTop 0)] with j h p a
    have b := log_pressure_lower h (n j)
    change (3*v j-3)*(3/2*z j-Real.log 27/2) ≤ _ at b
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right b (mul_pos a p).le)
    field_simp
    ring
  · filter_upwards [hb.eventually (eventually_ge_atTop 0),
      hz.eventually (eventually_gt_atTop 0),hv.eventually (eventually_gt_atTop 0)] with j h p a
    have b := log_pressure_upper c h (n j)
    change _ ≤ 6*v j+(3*v j+1)*(meshCost c+3/2*z j) at b
    refine le_trans (div_le_div_of_nonneg_right b (mul_pos a p).le) (le_of_eq ?_)
    field_simp
    ring

#print axioms XuGap.MagneticGrid.WilsonPatch.pressure_limit

end XuGap.MagneticGrid.WilsonPatch
