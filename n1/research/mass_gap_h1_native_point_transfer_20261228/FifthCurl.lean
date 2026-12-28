import D4Bridge.FifthSpace
import D4Bridge.CurlCore

/-! A single additional annular exponent on each chirality gives decay
of all Cartesian components by testing the quotient by fifthSpace. -/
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

omit [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
  [LocallyCompactSpace Λ] [SecondCountableTopology Λ] in
include h ht hk ha hl in
theorem cartesian_fifth
    (hr : ∀ z : WeylPair, curlSmall C (F.rightHook.currentCurl z))
    (hl' : ∀ z : WeylPair, curlSmall C (F.leftHook.currentCurl z))
    (μ ν ρ : Fin 4) :
    cartesian (F.tensor U κ l) μ ν ρ ∈ fifthSpace C := by
  let L := (fifthSpace C).mkQ
  apply (Submodule.Quotient.mk_eq_zero (fifthSpace C)).mp
  apply cartesian_zero L (F.tensor U κ l) _ μ ν ρ
  intro x y z
  apply (h.both ht hk ha).detects hl L _ _ x y z
  · intro i u
    apply (Submodule.Quotient.mk_eq_zero (fifthSpace C)).mpr
    exact fifth_action C (hr u) (Z.fields.susy.bandQ Z.energy i)
      (fun _ he => (Z.jointInterior.charge_actions _ Z.ground_energy i he).1.1)
      (fun _ he => C.oddQ he.le i (F.right_odd u))
  intro i u
  apply (Submodule.Quotient.mk_eq_zero (fifthSpace C)).mpr
  exact fifth_action C (hl' u) (Z.fields.susy.bandBar Z.energy i)
    (fun _ he => (Z.jointInterior.charge_actions _ Z.ground_energy i he).2.1)
    (fun _ he => C.oddBar he.le i (F.left_odd u))

include hb hv d d' h ht hk ha hl in
theorem sharp_tensor (w : WardLocality Z.fields)
    (sharp : ∀ z : WeylPair, curlSharp C (F.rightHook.currentCurl z) ∧
      curlSharp C (F.leftHook.currentCurl z))
    (μ ν ρ : Fin 4) :
    Tendsto (fun E : ℝ => ‖C.full (cartesian (F.tensor U κ l) μ ν ρ) E‖ / E^5)
      (𝓝[>] 0) (𝓝 0) :=
  cartesian_fifth C h ht hk ha hl
    (fun z => (core_curl_criterion C B hb hv d d' w z).1.mp (sharp z).1)
    (fun z => (core_curl_criterion C B hb hv d d' w z).2.mp (sharp z).2) μ ν ρ

#print axioms XuGap.NativeSchwartz.cartesian_fifth
#print axioms XuGap.NativeSchwartz.sharp_tensor
end XuGap.NativeSchwartz
