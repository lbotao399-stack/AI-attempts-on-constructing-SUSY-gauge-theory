import XuGap.TransportPower

/-! Uniform constants for a fixed physical period as the cutoff is removed. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Asymptotics
variable {β ρ V : ℕ → ℝ} {κ G : ℝ}

theorem vanish_suppression (h : Tendsto (fun i => β i * ρ i) atTop (𝓝 0)) (κ : ℝ) :
    Tendsto (fun i => suppression (β i) (ρ i) κ) atTop (𝓝 0) := by
  simpa only [suppression,zero_div,zero_pow (by decide : (2:ℕ) ≠ 0)] using
    (h.div_const κ).pow 2

theorem small_regime (h : Tendsto (fun i => β i * ρ i) atTop (𝓝 0)) (κ G : ℝ) :
    ∀ᶠ i in atTop, suppression (β i) (ρ i) κ * G ≤ 1/8 := by
  have hz := (vanish_suppression h κ).mul_const G
  exact (hz.eventually_lt_const (by norm_num : 0 * G < (1:ℝ)/8)).mono (fun _ he => he.le)

theorem pressure_regime (h : ∀ᶠ i in atTop, 0 ≤ V i ∧ V i ≤ G * (β i)^2) :
    V =O[atTop] (fun i => (β i)^2) := by
  refine IsBigO.of_bound G ?_
  filter_upwards [h] with i hi
  simpa only [Real.norm_eq_abs,abs_of_nonneg hi.1,abs_of_nonneg (sq_nonneg (β i))] using hi.2

theorem vanish_moment (h : Tendsto (fun i => β i * ρ i) atTop (𝓝 0))
    (hV : ∀ᶠ i in atTop, 0 ≤ V i ∧ V i ≤ G * suppression (β i) (ρ i) κ) :
    Tendsto V atTop (𝓝 0) := by
  apply tendsto_const_nhds.squeeze' (show Tendsto
    (fun i => G * suppression (β i) (ρ i) κ) atTop (𝓝 0) by
      simpa only [mul_zero] using (vanish_suppression h κ).const_mul G)
  · exact hV.mono fun _ hi => hi.1
  · exact hV.mono fun _ hi => hi.2

#print axioms XuGap.LocalIndex.vanish_suppression
#print axioms XuGap.LocalIndex.small_regime
#print axioms XuGap.LocalIndex.pressure_regime
#print axioms XuGap.LocalIndex.vanish_moment

end XuGap.LocalIndex
end
