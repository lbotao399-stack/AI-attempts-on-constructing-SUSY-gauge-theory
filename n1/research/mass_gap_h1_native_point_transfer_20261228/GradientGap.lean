import D4Bridge.FixedProfile
import D4Bridge.CurlGap

/-! Two annular estimates on the initial gradient give the sharp
curl profiles. The constants are uniform in the relative radius. The
energy thresholds at the sharp order may depend on that radius. -/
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

variable {U : SpinStress V} {κ : ℝ} {l : ℂ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (h : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (hl : l = Complex.I ∨ l = -Complex.I)
    (i : TripleIndex → ι)
    (matchTest : ∀ p, C.represents (i p) (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2))
    (w : WardLocality Z.fields)
    (r : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 → sharpGradient Z.shell C.primary v w)
    (r' : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      sharpGradient Z.shell.reflect C.secondary (conj v * Complex.I) w)

include hb hv d d' h ht hk ha hl matchTest w r r' in
theorem gradient_small_tensor : Z.smallTensor i :=
  sharp_small_tensor C B hb hv d d' h ht hk ha hl i matchTest w (fixed_chiral C hv r r')

include hb hv d d' h ht hk ha hl matchTest w r r' in
theorem gap_of_fixed_gradients (hi : ∀ p, Z.fields.conjugate (i p) = i p)
    (stress : StressSystem Z.fields i) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 :=
  gap_of_curl_profiles C B hb hv d d' h ht hk ha hl i matchTest w (fixed_chiral C hv r r')
    hi stress

#print axioms XuGap.NativeSchwartz.gradient_small_tensor
#print axioms XuGap.NativeSchwartz.gap_of_fixed_gradients
end XuGap.NativeSchwartz
