import D4Bridge.RawSmallShell
import XuGap.NativeOriginalE4ActualSourcePacket948

/-! Pass the norm decay obtained independently on the original physical circles to the two actual time reads. The conjugate test stays on the same spectrum. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
open scoped SchwartzMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}


theorem odd_shell_of_decay {x : V} (hx : ∀ f, F.smear f false x = 0)
    (h : nativeE4CurlDecay C x) : OriginalE4OddShellBound851 C x := by
  let i := C.label true x
  unfold nativeE4CurlDecay at h
  rw [nativeE4OddLabel C hx] at h
  change Tendsto (fun E : ℝ => ‖physicalPoint (Z.fields.form i) E 0‖ / E^((9:ℝ)/2))
    (𝓝[>] 0) (𝓝 0) at h
  have adj : Tendsto (fun E : ℝ =>
      ‖physicalPoint (Z.fields.form (Z.fields.conjugate i)) E 0‖ / E^((9:ℝ)/2))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [originalE4PhysicalConjugate851 (Z := Z) i,ContinuousLinearMap.adjoint.norm_map]
      using h
  intro e he _ he₀ U hU f η _ hη hf r
  have hc := (actualDiamond_support η hη f hf).1
  constructor
  · exact raw_small_shell (Z.fields.conjugate i) e he he₀ adj U hU f hc r
  rw [Z.fields.involutive]
  have hg : HasCompactSupport (⇑(actualConjugateSpaceTest f) : Momentum → ℂ) := by
    change IsCompact (tsupport (⇑(actualConjugateSpaceTest f) : Momentum → ℂ))
    rw [actualConjugateSpaceTest_tsupport]
    exact hc
  exact raw_small_shell i e he he₀ h U hU _ hg r

#print axioms XuGap.NativeSchwartz.odd_shell_of_decay
end XuGap.NativeSchwartz
