import OrbitUnscaled

/-! # Recovering normalized compactness at a nonzero limiting vacuum -/
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000
set_option maxHeartbeats 800000
namespace Paper.Occupied
open YM YM.Lattice YM.CF YM.CF.Fock YM.CF.Tulip YM.CF.Spire YM.CF.Skye YM.CF.Scree
open MeasureTheory TopologicalSpace Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
attribute [local instance] opCStarAlgebra

variable {N : Side}

def retainedUnit (N : Side) : integrableOperators N :=
  (integrable_const (μ:=city N) (1 : FC (Single N))).toL1 _

variable {v : ℕ → OrbitVector N} {c : ℕ → ℂ}
    {ψ : integrableOperators N →L[ℂ] ℂ}
    (h : ∀ (F : Orbit N → FC (Single N)) (hF : Integrable F (city N)),
      Tendsto (fun k => c k * orbitValue (fun u => acts (F u) (v k u)))
        atTop (𝓝 (ψ (hF.toL1 F))))

include h in
theorem compensated_vacuum :
    Tendsto (fun k => c k * orbitValue (v k)) atTop (𝓝 (ψ (retainedUnit N))) := by
  simpa only [YM.CF.act_one,retainedUnit] using h (fun _ => 1) (integrable_const _)

include h in
theorem compensated_normalize (hz : ψ (retainedUnit N) ≠ 0)
    (F : Orbit N → FC (Single N)) (hF : Integrable F (city N)) :
    Tendsto (fun k => retainedRatio (v k) F) atTop
      (𝓝 (ψ (hF.toL1 F) / ψ (retainedUnit N))) := by
  have hv := compensated_vacuum h
  refine ((h F hF).div hv hz).congr' ?_
  filter_upwards [hv.eventually_ne hz] with k hk
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hk)

theorem compensated_vector_bound {b : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hv : Tendsto (fun k => c k * orbitValue (v k)) atTop (𝓝 z))
    (hb : ∀ᶠ k in atTop, ∀ᵐ u ∂city N, ‖c k • v k u‖ ≤ b) :
    ∀ᶠ k in atTop, ∀ᵐ u ∂city N, ‖(orbitValue (v k))⁻¹ • v k u‖ ≤ 2 * b / ‖z‖ := by
  have hp := norm_pos_iff.mpr hz
  filter_upwards [hb, hv.norm.eventually (lt_mem_nhds (half_lt_self hp)),
    hv.eventually_ne hz] with k hk hk' hn
  have hvk := right_ne_zero_of_mul hn
  filter_upwards [hk] with u hu
  have he : (c k * orbitValue (v k)) • ((orbitValue (v k))⁻¹ • v k u) = c k • v k u := by
    rw [← mul_smul,mul_assoc,mul_inv_cancel₀ hvk,mul_one]
  rw [← he,norm_smul] at hu
  apply (le_div_iff₀ hp).mpr
  linarith only [hu,mul_le_mul_of_nonneg_right hk'.le
    (norm_nonneg ((orbitValue (v k))⁻¹ • v k u))]

end
end Paper.Occupied
