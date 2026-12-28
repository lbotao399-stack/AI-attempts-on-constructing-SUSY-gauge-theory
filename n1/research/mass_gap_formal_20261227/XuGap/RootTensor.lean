import XuGap.ChartAssembly
import XuGap.RootVariation

/-!
# Real tensor from the two physical roots

Keep the second phase in its own inverse. Form both spin curls
before testing the real tensor in the common shell quotient.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {v : ℂ} (hv : v ≠ 0)
    (d : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      Z.shell.RootedGradient 1 C.primary v w)
    (d' : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      Z.shell.reflect.RootedGradient 1 C.secondary (conj v * Complex.I) w)

variable {U : SpinStress V} {κ : ℝ} {l : ℂ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (h : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (hl : l = Complex.I ∨ l = -Complex.I)
    (χ : CompactTransfer) (hc : 0 ∉ tsupport χ.f)

include hv d d' h ht hk ha hl hc in
theorem MultipletChart.root_tensor (μ ν ρ : Fin 4) :
    ShellEstimate J.interior Z.fields.vacuum 1 5 (3/2)
      (lowShell (Z.shell.read χ.test (C.full (cartesian (F.tensor U κ l) μ ν ρ)))) := by
  let K := (shellClass J.interior (Z.fields.vacuum : H) 1 5 (3/2)).comp
    ((Z.shell.read χ.test).comp C.full)
  apply shellClass_zero_iff.mp
  apply cartesian_zero K (F.tensor U κ l) _ μ ν ρ
  intro x y z
  apply (h.both ht hk ha).detects hl K _ _ x y z
  · intro i u
    apply shellClass_zero_iff.mpr
    exact C.right_orbit.action_estimate χ i u (Z.jointInterior.root_action _
      Z.ground_energy i hv (fun a _ => C.right_band a) d χ hc (spinUnit 0) (spinUnit 1) u).1
  intro i u
  apply shellClass_zero_iff.mpr
  rw [← Z.shell.reflect_read χ]
  have k : conj v * Complex.I ≠ 0 := mul_ne_zero (by simpa using hv) Complex.I_ne_zero
  exact C.left_orbit.action_estimate χ.reflect i u (Z.jointInterior.root_action _
    Z.ground_energy i k (fun a _ => C.left_band a) d' χ.reflect
      (CompactTransfer.reflect_away hc) (spinUnit 0) (spinUnit 1) u).2

#print axioms XuGap.MultipletChart.root_tensor

end XuGap
