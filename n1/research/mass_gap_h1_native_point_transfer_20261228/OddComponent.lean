import D4Bridge.ForwardProfile
import XuGap.RootComponent
import XuGap.ActualOddCurlStrict

/-! For a pure odd field the chart already supplies the operator used
in the physical annuli. No independent matching data enter here. -/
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

theorem odd_label {x : V} (h : ∀ f, F.smear f false x = 0) :
    C.full x = originOp (Z.fields.form (C.label true x)) := by
  funext E
  rw [C.split,C.absent h E,zero_add]
  rfl

theorem chart_local_read {x : V} (h : ∀ f, F.smear f false x = 0)
    (g : 𝓢(Momentum,ℂ)) {E : ℝ} (he : 0 < E) (r : ℝ) :
    Z.shell.read g (C.full x) E r =
    localRead (Z.fields.form (C.label true x)) g E (r*E) := by
  change shellRead g (r*E) (fun t => Z.shell.shift E t (C.full x E)) = _
  have ht : (fun t => Z.shell.shift E t (C.full x E)) =
      (fun t => J.transport t (originOp (Z.fields.form (C.label true x)) E)) := by
    funext t
    rw [C.shift he.le,odd_label C h]
  rw [ht]
  rfl

theorem curl_estimates {v : ℂ} (hv : v ≠ 0)
    (d : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      Z.shell.RootedGradient 1 C.primary v w)
    (d' : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      Z.shell.reflect.RootedGradient 1 C.secondary (conj v * Complex.I) w)
    (z : WeylPair) :
    ShellEstimate J.interior Z.fields.vacuum 1 (9/2) (3/2)
      (lowShell (Z.shell.read centerRing.test (C.full (F.rightHook.currentCurl z)))) ∧
    ShellEstimate J.interior Z.fields.vacuum 1 (9/2) (3/2)
      (lowShell (Z.shell.read centerRing.test (C.full (F.leftHook.currentCurl z)))) := by
  constructor
  · exact C.right_orbit.odd_curl_estimate centerRing z (ShellTranslations.root_curl hv
      (fun u _ => C.right_band u) d centerRing centerRing_zero (spinUnit 0) (spinUnit 1) z)
  rw [← Z.shell.reflect_read centerRing]
  have k : conj v * Complex.I ≠ 0 := mul_ne_zero (by simpa using hv) Complex.I_ne_zero
  exact C.left_orbit.odd_curl_estimate centerRing.reflect z (ShellTranslations.root_curl k
    (fun u _ => C.left_band u) d' centerRing.reflect
      (CompactTransfer.reflect_away centerRing_zero) (spinUnit 0) (spinUnit 1) z)

#print axioms XuGap.NativeSchwartz.odd_label
#print axioms XuGap.NativeSchwartz.chart_local_read
#print axioms XuGap.NativeSchwartz.curl_estimates
end XuGap.NativeSchwartz
