import XuGap.VacuumCountable
import XuGap.RootTensor

/-!
# One physical tensor component

Use a single shell estimate for the transfer tail and the strict
bound after summation. Remove the timelike projection only at the
vacuum, using the actual local spectral resolution.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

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

include hb hv d d' h ht hk ha hl matchTest in
theorem MultipletChart.root_component (hc : countableFields V) (p : TripleIndex) :
    ∃ R : ℝ, 0 ≤ R ∧
      (∀ E : ℝ, 0 < E → E ≤ 1/8 → ‖Z.tensorFamily i p E‖ ≤ R*E^5) ∧
      StrictVacuum (Z.tensorFamily i p) Z.fields.vacuum ∧
      ∀ E, 0 < E → E ≤ 1/8 → ∀ n : ℕ,
        ‖Z.shell.innerCut (Z.tensorFamily i p) E n‖ ≤ R*E^5*(1/2:ℝ)^(3*n) := by
  obtain ⟨μ,hμ,⟨D⟩⟩ := C.local_spectrum hc
  letI := hμ
  obtain ⟨R,hr,b,w⟩ := lowShell_estimates
    (C.root_tensor hv d d' h ht hk ha hl centerRing centerRing_zero p.1 p.2.1 p.2.2)
  let X := C.full (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2)
  have t : Z.tensorFamily i p = X := (C.read_origin (matchTest p)).symm
  have u := Z.physical_outer i Z.shell_agrees p
  rw [t] at u ⊢
  have tail (E : ℝ) (he : 0 < E) (hu : E ≤ 1/8) :
      Tendsto (Z.shell.innerCut X E) atTop (𝓝 0) :=
    PointMultiplet.tensor_submodule (F := F) (Z := vanishingReads Z.shell C.full E)
      (C.right_orbit.vanishing he (by linarith)) U κ l p.1 p.2.1 p.2.2
  refine ⟨8/7*R,by positivity,fun _ => u.bound tail b hr,?_,fun E he hu n => ?_⟩
  · have g := u.strict tail b hr (fun _ he => Z.jointInterior.contract he) w
    refine g.congr' ?_
    filter_upwards [low_energy] with E he
    dsimp only [X]
    rw [(C.cover D B hb).tensor_fixed Measure.haar (C.resolution D) Z.ground_energy he.1
      (by linarith [he.2]) (C.actions he.1.le) (h.both ht hk ha) hl p.1 p.2.1 p.2.2]
  rw [mul_assoc (8/7) R (E^5)]
  exact u.tail tail b hr he hu n

#print axioms XuGap.MultipletChart.root_component

end XuGap
