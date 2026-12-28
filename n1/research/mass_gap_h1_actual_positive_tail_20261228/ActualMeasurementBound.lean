import XuGap.PhysicalBand
import XuGap.ActualPositiveShellTail
import XuGap.ActualMeasurementZeroTail
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (G : Superalgebra T.resolution.smooth)
variable (g : Grading T.resolution.smooth) (w : WardCore G g)
variable (p : EnergyCut (G.P 0) T.cut) {K : ℝ} (hk : 0 ≤ K)
include w hk in
theorem actualMeasurement_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E r : ℝ} (he : 0 < E) (hr : 0 < r), r*E ≤ 1 →
      ∀ (A : LocalReading G g r K),
      MeasurementOrbit g p he hr 24 K (T.moving A.op E r) →
      Tendsto (fun j => shellRead centerTest.test (shrinkingTransfer (r*E) j) (T.moving A.op E r))
        atTop (𝓝 0) →
      ‖compressed (T.cut E) A.op‖ ≤ C*(r*E) := by
  obtain ⟨C,hC,h⟩ := measurement_smoothed_of_zero_tail w p 24 hk
  refine ⟨C,hC,?_⟩
  intro E r he hr hu A o ht
  obtain ⟨hTrans⟩ := T.transfers A.op he.le hr.le
  have hbnd := h he hr hu _ (T.moving_regular A.op he.le r) hTrans o ht
  rw [JointSpectrum.moving,smul_zero,T.transport_zero] at hbnd
  exact hbnd
#print axioms XuGap.actualMeasurement_bound
end XuGap
