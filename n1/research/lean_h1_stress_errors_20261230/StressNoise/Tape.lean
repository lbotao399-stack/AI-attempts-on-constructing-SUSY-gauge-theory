import StressNoise.Outliers
import Calibration.Bits

/-! The ideal unobserved quadratic for the scheduled pair. Only its values at one, two and three enter the error hypothesis. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.StressNoise

set_option maxHeartbeats 600000

open XuGap.VacuumStress Calibration
open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) (cover : pointLabels C) {K : TensorBasis V}
    {z : ℕ → Momentum} (hz : DenseRange z)
variable {t : ℝ}

def tape (C : MultipletChart Z F) (z : ℕ → Momentum)
    (t : ℝ) (e : Menu K ↪ ℕ) (n : ℕ) : Curve :=
  if h : ∃ b, scheduled z e n b then
    totalCurve C K z t h.choose.1 h.choose.2 n n else ⟨0,0,0⟩

omit [MeasurableSpace Λ] in
theorem scheduled_tape {e : Menu K ↪ ℕ} {n : ℕ} {b : Menu K} (h : scheduled z e n b) :
    tape C z t e n = totalCurve C K z t b.1 b.2 n n := by
  have he : ∃ a, scheduled z e n a := ⟨b,h⟩
  rw [tape,dif_pos he,e.injective (he.choose_spec.1.trans h.1.symm)]

include P in
theorem scheduled_values (ht : 0 ≤ t) {e : Menu K ↪ ℕ} {n : ℕ} {b : Menu K}
    (h : scheduled z e n b) (r : ℝ) :
    quad (tape C z t e n) r =
      cost C r⁻¹ K z t b.1 n + cost C r⁻¹ K z t b.2 n := by
  rw [scheduled_tape h,total_eq P ht h.2.1 h.2.2,cost,cost,square_eq J ht,square_eq J ht]

include P in
theorem common_zero (ht : 0 ≤ t) (e : Menu K ↪ ℕ) {κ : ℝ}
    (h : weakNormalization C κ) (n : ℕ) :
    quad (tape C z t e n) κ⁻¹ = 0 := by
  unfold tape
  split
  · rename_i he
    rw [total_eq P ht he.choose_spec.2.1 he.choose_spec.2.2,inv_inv,
      entry_exact P h _ he.choose_spec.2.1,entry_exact P h _ he.choose_spec.2.2]
    simp
  · simp [quad]

include P in
theorem trace_lower (ht : 0 ≤ t) (e : Menu K ↪ ℕ) (n : ℕ) (x : ℝ) :
    traceLoss C z t e n ≤ quad (tape C z t e n) x := by
  unfold tape traceLoss
  split
  · rename_i he
    exact min_le_of_right_le (residual_le
      (total_convex P ht he.choose_spec.2.1 he.choose_spec.2.2) x)
  · simp [quad]

#print axioms XuGap.StressNoise.tape
#print axioms XuGap.StressNoise.scheduled_tape
#print axioms XuGap.StressNoise.scheduled_values
#print axioms XuGap.StressNoise.common_zero
#print axioms XuGap.StressNoise.trace_lower

end XuGap.StressNoise
