import H1Sampling.Batch
import D4Bridge.CurrentProfile

/-! Specialization to the original FZ stress. The wall is a fixed compact
test, and each reading can be expressed in the native field chart. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical ContDiff ENat
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

theorem original_read (C : MultipletChart Z F) (κ : ℝ) (a : ι) (g : SpaceTest) (j : HookIdx)
    {t : ℝ} (ht : 1 ≤ t) (v : J.resolution.smooth) :
    errorRead C (fzStress F κ) a g j t v v =
      ⟪v,probeWord (Z.fields.smear a g).act (stressForm C κ j 0 (fixedProfile t)) v⟫_ℂ -
      ⟪v,momentumAction (Z := Z) a g j v⟫_ℂ := by
  rw [errorRead_eq,MultipletChart.measuredStress,native_current C κ j 0 (fixedProfile_compact ht)]
  rfl

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (P : PointParity R) (cover : pointLabels C) (K : TensorBasis V)

include P cover in
theorem current_samples_iff (κ : ℝ) :
    sampledNormalization C (fzStress F κ) K (TopologicalSpace.denseSeq Momentum)
      (1 + Complex.I) ↔ weakNormalization C κ :=
  (sampled_iff P (fun x y t => fz_even F κ t x y) (normalized_conservation κ)
    cover (TopologicalSpace.denseRange_denseSeq Momentum) standard_phase).trans (current_limit_iff P κ)

include P cover in
theorem current_batch_iff (κ : ℝ) (e : ReadingIndex K ↪ ℕ) :
    batchTest C (fzStress F κ) (TopologicalSpace.denseSeq Momentum)
      (1 + Complex.I) e ↔ weakNormalization C κ :=
  (batch_iff P (fun x y t => fz_even F κ t x y) (normalized_conservation κ)
    cover (TopologicalSpace.denseRange_denseSeq Momentum) standard_phase e).trans (current_limit_iff P κ)

#print axioms XuGap.NativeSchwartz.original_read
#print axioms XuGap.NativeSchwartz.current_samples_iff
#print axioms XuGap.NativeSchwartz.current_batch_iff

end XuGap.NativeSchwartz
