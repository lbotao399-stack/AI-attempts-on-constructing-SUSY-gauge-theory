import D4Bridge.OddCriterion
import XuGap.MultipletCurrents

/-! The local spectral resolution removes the projection at the vacuum
in both chiral sectors before applying the annular criterion. -/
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
    [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    (C : MultipletChart Z F)
    (B : SpinKinematics Z.action) (hb : C.axialCovariance B)

variable {v : ℂ} (hv : v ≠ 0)
    (d : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      Z.shell.RootedGradient 1 C.primary v w)
    (d' : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      Z.shell.reflect.RootedGradient 1 C.secondary (conj v * Complex.I) w)


def curlSmall (x : V) : Prop :=
  Tendsto (fun E : ℝ => ‖C.full x E‖ / E^((9:ℝ)/2)) (𝓝[>] 0) (𝓝 0)

def curlSharp (x : V) : Prop :=
  SharpAnnuli (Z.fields.form (C.label true x)) (9/2)

include hb hv d d' in
theorem curl_criterion (hc : countableFields V) (w : WardLocality Z.fields)
    (z : WeylPair) :
    (curlSharp C (F.rightHook.currentCurl z) ↔ curlSmall C (F.rightHook.currentCurl z)) ∧
    (curlSharp C (F.leftHook.currentCurl z) ↔ curlSmall C (F.leftHook.currentCurl z)) := by
  obtain ⟨μ,hμ,⟨D⟩⟩ := C.local_spectrum hc
  letI := hμ
  have hf (E : ℝ) (he : 0 < E) (hu : E ≤ 1/8) :=
    (C.cover D B hb).current_fixed Measure.haar (C.resolution D)
      Z.ground_energy he (by linarith : E ≤ 1) (C.actions he.le) z
  have tail (E : ℝ) (he : 0 < E) (hu : E ≤ 1/8) :=
    F.currentCurl_submodule (vanishingReads Z.shell C.full E)
      (C.right_orbit.vanishing he (by linarith)) z
  obtain ⟨hr,hl⟩ := curl_estimates C hv d d' z
  exact ⟨odd_criterion C (F.right_odd z) (fun E he hu => (tail E he hu).1) hr
      (fun E he hu => (sub_eq_zero.mp (hf E he hu).1).symm) (by norm_num) (by norm_num) w,
    odd_criterion C (F.left_odd z) (fun E he hu => (tail E he hu).2) hl
      (fun E he hu => (sub_eq_zero.mp (hf E he hu).2).symm) (by norm_num) (by norm_num) w⟩

#print axioms XuGap.NativeSchwartz.curlSmall
#print axioms XuGap.NativeSchwartz.curlSharp
#print axioms XuGap.NativeSchwartz.curl_criterion
end XuGap.NativeSchwartz
