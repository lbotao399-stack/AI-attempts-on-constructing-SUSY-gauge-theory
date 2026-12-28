import D4Bridge.ShellVacuum

/-! The interior projection fixes the vacuum column here. The coarse
estimate and both vacuum limits follow from data for the same odd field. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)

variable {x : V} {d : ℝ}
    (hx : ∀ f, F.smear f false x = 0)
    (hz : ∀ E : ℝ, 0 < E → E ≤ 1/8 → x ∈ vanishingReads Z.shell C.full E)
    (ht : ShellEstimate J.interior Z.fields.vacuum 1 d (3/2)
      (lowShell (Z.shell.read centerRing.test (C.full x))))

    (hf : ∀ E : ℝ, 0 < E → E ≤ 1/8 →
      J.interior E (C.full x E Z.fields.vacuum) = C.full x E Z.fields.vacuum)

include hx hz ht hf in
theorem odd_criterion (hd : 3/2 ≤ d) (hu : d ≤ 6)
    (w : WardLocality Z.fields) :
    SharpAnnuli (Z.fields.form (C.label true x)) d ↔
      Tendsto (fun E : ℝ => ‖C.full x E‖ / E^d) (𝓝[>] 0) (𝓝 0) := by
  have hv : Tendsto (fun E : ℝ => ‖C.full x E Z.fields.vacuum‖ / E^d)
      (𝓝[>] 0) (𝓝 0) := by
    refine (shell_and_vacuum C hz ht).2.congr' ?_
    filter_upwards [low_energy] with E he
    rw [hf E he.1 he.2]
  rw [odd_label C hx] at hv ⊢
  exact forward_profile_iff Z _ hd hu w hv (shell_small C hx hz ht)

#print axioms XuGap.NativeSchwartz.odd_criterion
end XuGap.NativeSchwartz
