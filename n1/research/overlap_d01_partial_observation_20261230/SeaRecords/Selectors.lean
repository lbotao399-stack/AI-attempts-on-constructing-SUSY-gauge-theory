import SeaRecords.RealAxis

/-! A conditional optimal phase on a real axis is a sign. The maximizing sign may depend on the retained record. -/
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
theorem mean_real (μ : @Measure X m₀) (m : MeasurableSpace X)
    (hr : ∀ x, conj (z x) = z x) (x : X) : conj (mean μ m z x) = mean μ m z x := by
  have ei : (fun x => (z x).im) = (0 : X → ℝ) :=
    funext fun y => Complex.conj_eq_iff_im.mp (hr y)
  unfold mean
  rw [ei]
  simp

theorem unit_sign {w : ℂ} (hr : conj w = w) (hu : ‖w‖ = 1) : w = 1 ∨ w = -1 := by
  obtain ⟨r,rfl⟩ := Complex.conj_eq_iff_real.mp hr
  rw [Complex.norm_real, Real.norm_eq_abs] at hu
  have t : r ^ 2 = 1 := by rw [← sq_abs,hu,one_pow]
  rcases sq_eq_one_iff.mp t with h|h <;> simp [h]

theorem value_on_axis (μ : @Measure X m₀)
    (hr : ∀ x, conj (z x) = z x) : conj (∫ x, z x ∂μ) = ∫ x, z x ∂μ := by
  rw [← integral_conj]
  simp_rw [hr]

theorem aligned_sign (μ : @Measure X m₀) (m : MeasurableSpace X)
    (hr : ∀ x, conj (z x) = z x) (x : X) :
    choosePhase μ m z x = 1 ∨ choosePhase μ m z x = -1 :=
  unit_sign (phase_real (mean_real μ m hr x)) (phase_unit μ m z x)

def positiveHalf (q : X → ℂ) (x : X) : ℂ := (q x + 1) / 2

theorem half_meas (hq : Measurable[m] q) : Measurable[m] (positiveHalf q) :=
  (hq.add_const _).div_const _

theorem sign_is_event (h : ∀ x, q x = 1 ∨ q x = -1) (x : X) :
    positiveHalf q x = 0 ∨ positiveHalf q x = 1 := by
  rcases h x with he|he <;> norm_num [positiveHalf,he]

theorem event_unit (h : ∀ x, q x = 0 ∨ q x = 1) (x : X) : ‖q x‖ ≤ 1 := by
  rcases h x with he|he <;> simp [he]

#print axioms XuGap.SeaRecords.mean_real
#print axioms XuGap.SeaRecords.unit_sign
#print axioms XuGap.SeaRecords.value_on_axis
#print axioms XuGap.SeaRecords.aligned_sign
#print axioms XuGap.SeaRecords.positiveHalf
#print axioms XuGap.SeaRecords.half_meas
#print axioms XuGap.SeaRecords.sign_is_event
#print axioms XuGap.SeaRecords.event_unit

end XuGap.SeaRecords
