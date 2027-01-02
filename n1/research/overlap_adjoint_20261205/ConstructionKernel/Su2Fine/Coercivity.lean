import Su2Fine.Inverse

/-! From the cell inequality to a uniform inverse. The real-part estimate retains the full massless operator and the positive mass correction. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable [NeZero n] {β : ℝ} {U : Config (n*3)}

theorem lift_lower (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    {m : ℝ} (hm : 0 ≤ m) (v : Test (Slot (n*3)))
    (hg : len v^2 ≤ len (average U *ᵥ v)^2 + 6/5 * gradient U v + 3/32 * len v^2) :
    len v^2 ≤ 10000 * form (lifted U m) v := by
  rw [lifted_form h]
  linarith only [hg,gradient_upper h v,sq_nonneg (len v - 100 * len (overlap U *ᵥ v)),
    sq_nonneg (len v),sq_nonneg (len (average U *ᵥ v)),sq_nonneg (len (overlap U *ᵥ v)),
    mul_nonneg hm (sq_nonneg (len ((1-overlap U) *ᵥ v)))]

theorem charged_length (U : Config (n*3)) (m : ℝ) (v : Test (Slot (n*3))) :
    len ((charge * lifted U m) *ᵥ v) = len (lifted U m *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec]
  exact column_length _ charge_isometry _

theorem both_inverses (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    {m : ℝ} (hm : 0 ≤ m)
    (hg : ∀ v, len v^2 ≤ len (average U *ᵥ v)^2 + 6/5 * gradient U v + 3/32 * len v^2) :
    ∀ A ∈ ({lifted U m, charge * lifted U m} : Set (Op (n*3))),
      IsUnit A ∧ IsUnit (star A) ∧ ‖A⁻¹‖ ≤ 10000 ∧ ‖(star A)⁻¹‖ ≤ 10000 := by
  have hv := form_to_length (lifted U m) (by norm_num : (0:ℝ)<10000)
    (fun v => lift_lower h hm v (hg v))
  intro A hA
  apply inverse_bound A (by norm_num : (0:ℝ)<10000)
  rcases hA with rfl|hA
  · exact hv
  change A = charge * lifted U m at hA
  intro v
  rw [hA,charged_length]
  exact hv v

end XuGap.Su2Construction.Fine
end
