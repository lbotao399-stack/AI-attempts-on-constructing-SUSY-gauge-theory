import SeaRecords.Halves

/-! Optimal one-event detection for a real charge. First align the conditional signs with the total, even when the total is zero. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRecords

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator
variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : @Measure X m₀}
variable {q z : X → ℂ}
theorem joint_unit {a b : ℂ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

theorem max_event [IsFiniteMeasure μ] (hm : m ≤ m₀) (hz : Integrable z μ)
    (hr : ∀ x, conj (z x) = z x) :
    ∃ q : X → ℂ, Measurable[m] q ∧ (∀ x, q x = 0 ∨ q x = 1) ∧
    ‖∫ x, q x * z x ∂μ‖ = (visible μ m z + ‖∫ x, z x ∂μ‖) / 2 := by
  let a := ∫ x, z x ∂μ
  let u := conj (phase a)
  have hu : ‖u‖ = 1 := by unfold u; rw [RCLike.norm_conj,phase_norm]
  have eu : u = 1 ∨ u = -1 := by
    have h : conj (phase a) = phase a := phase_real (value_on_axis μ hr)
    exact unit_sign (congrArg conj h) hu
  let r := fun x => u * choosePhase μ m z x
  have hmR : Measurable[m] r := measurable_const.mul (phase_meas μ m z)
  have hb : ∀ x, ‖r x‖ ≤ 1 := fun x => by simp [r,norm_mul,hu,phase_unit]
  refine ⟨positiveHalf r,half_meas hmR,sign_is_event (fun x =>
    joint_unit eu (aligned_sign μ m hr x)),?_⟩
  have e : (∫ x, r x * z x ∂μ) = u * (visible μ m z : ℂ) := by
    simp only [r,mul_assoc]
    rw [integral_const_mul,attain hm hz]
  have t := double_integral hm hz hmR hb
  have j : (∫ x, z x ∂μ) = (‖a‖:ℂ) * u := (reverse_phase a).symm
  rw [e,j,mul_comm (‖a‖:ℂ),← mul_add,← Complex.ofReal_add] at t
  have d := congrArg norm t
  rw [norm_mul,Complex.norm_ofNat,norm_mul,hu,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg (visible_nonneg _ _ _) (norm_nonneg _))] at d
  change _ = (visible μ m z + ‖a‖)/2
  linarith

#print axioms XuGap.SeaRecords.joint_unit
#print axioms XuGap.SeaRecords.max_event

end XuGap.SeaRecords
