import D4Bridge.StationaryPoint
import D4Bridge.PointDetect
import D4Bridge.CornerDetection

/-! The only translation invariant scalar with vanishing vacuum value is zero on the test-detected multiplet. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

theorem stationary_zero (det : slotDetection C) {v : V} (hv : C.HasParity false v)
    (hd : ∀ i j, F.deriv i j v = 0) (hz : C.point v Z.fields.vacuum Z.fields.vacuum = 0) :
    v = 0 := by
  apply F.detects
  intro t p
  rw [map_zero]
  cases p
  · refine det false v ?_ t
    intro f hf
    let i := C.label false v
    let A := Z.fields.smear i f
    have h : A.act = (A.scaled 0).act := by
      apply corner_detection
      intro n
      have hn : 0 ≤ (n:ℝ) := by positivity
      have he : 0 ≤ (n:ℝ)*physicalUnit := mul_nonneg hn physicalUnit.property.1.le
      have e : originOp (Z.fields.form i) ((n:ℝ)*physicalUnit) = 0 :=
        (C.single hv.1 _).symm.trans (centered_stationary C hv hd hz he)
      rw [CoreField.corner_scale,Pi.smul_apply,zero_smul]
      dsimp only [A]
      rw [Z.smear_corner i physicalUnit f hf hn,Z.point_move i he,e]
      simp [JointSpectrum.moving,compressed]
    exact (C.sample f hf false v).trans (h.trans (zero_smul ℂ A.act))
  · exact hv.1 t

#print axioms XuGap.NativeSchwartz.stationary_zero
end XuGap.NativeSchwartz
