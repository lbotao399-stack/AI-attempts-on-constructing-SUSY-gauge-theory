import PhysicalReading
import VacuumBounds

/-! # Doubled lattice measure with occupied states

Pass the orientation constant through the gauge integral before taking
the vacuum quotient. In particular there is no pointwise division by
the overlap, even for test insertions at coincident sites. -/
namespace Paper.Occupied
open MeasureTheory
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} {β t : ℝ} {c : SU2 → ℝ}

def seaDensity (β : ℝ) (c : SU2 → ℝ) (O : GaugeField (N*2) → Grassmann N)
    (U : GaugeField (N*2)) : ℂ :=
  wilsonWeight β c U * amplitude (opposite N) (fermionLinks U) (O U)

theorem density_eq (h : ∀ U : GaugeField (N*2), wilsonWeight β c U ≠ 0 →
    Regular (fermionLinks U)) (O : GaugeField (N*2) → Grassmann N) (U : GaugeField (N*2)) :
    seaDensity β c O U = ConnectedCutoff.reading β c O U / massIntegral N := by
  rw [eq_div_iff mass_ne,seaDensity,ConnectedCutoff.reading]
  by_cases z : wilsonWeight β c U = 0
  · simp [z]
  rw [mul_assoc,physical_reading _ _ (h U z)]

theorem sea_integral (h : ∀ U : GaugeField (N*2), wilsonWeight β c U ≠ 0 →
    Regular (fermionLinks U)) (O : GaugeField (N*2) → Grassmann N) :
    (∫ U, seaDensity β c O U ∂gaugeMeasure (N*2)) =
      latticeIntegral β c O / massIntegral N := by
  simp_rw [density_eq h O]
  rw [integral_div]
  rfl

theorem sea_expectation (h : ∀ U : GaugeField (N*2), wilsonWeight β c U ≠ 0 →
    Regular (fermionLinks U)) (O : GaugeField (N*2) → Grassmann N) :
    (∫ U, seaDensity β c O U ∂gaugeMeasure (N*2)) /
      (∫ U, seaDensity (N:=N) β c (fun _ => 1) U ∂gaugeMeasure (N*2)) =
      expectation β c O := by
  rw [sea_integral h,sea_integral h,div_div_div_cancel_right₀ mass_ne]
  rfl

theorem sea_smooth (β : ℝ) (hc : IsCutoff c) {O : GaugeField (N*2) → Grassmann N} (hO : Tame O) :
    Integrable (seaDensity β c O) (gaugeMeasure (N*2)) ∧
      (∫ U, seaDensity (N:=N) β c (fun _ => 1) U ∂gaugeMeasure (N*2)) ≠ 0 := by
  obtain ⟨h,hv,_⟩ := (step03 (N:=N)).2.2.1 β c hc
  rw [funext (density_eq h O),sea_integral h]
  exact ⟨(ConnectedCutoff.finite hc hO).div_const _,ne_of_gt hv⟩

open ConnectedCutoff

theorem sea_sharp (B : YM.RG.Clip) (b : ℝ) (ht : 0 < t) (hs : t ≤ 1/2000)
    {O : GaugeField (N*2) → Grassmann N} (hO : Tame O) :
    Integrable (seaDensity 0 (actionCutoff t b (flowAction B)) O) (gaugeMeasure (N*2)) ∧
    (∫ U, seaDensity (N:=N) 0 (actionCutoff t b (flowAction B))
      (fun _ => 1) U ∂gaugeMeasure (N*2)) ≠ 0 := by
  have h : ∀ U : GaugeField (N*2), wilsonWeight 0 (actionCutoff t b (flowAction B)) U ≠ 0 →
      Regular (fermionLinks U) := by
    intro U hu
    apply collar_regular hs
    apply (faceMask_iff U t).mp
    by_contra he
    exact hu (by rw [bare_weight,if_neg he])
  obtain ⟨hi,hv⟩ := action_finite (b:=b) (flowAction_smooth B) ht hs hO
  rw [funext (density_eq h O),sea_integral h]
  exact ⟨hi.div_const _,div_ne_zero hv mass_ne⟩

end
end Paper.Occupied
