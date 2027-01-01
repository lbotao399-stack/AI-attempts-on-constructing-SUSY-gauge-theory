import XuGap.ChartResolution
import XuGap.ChartSpin
import XuGap.ConeLow
import XuGap.ConeTensor
import XuGap.HookAction
import XuGap.RootVariation
import XuGap.VacuumCountable

/-! Specialize the proofs in XuGap.RootTensor and XuGap.RootComponent to the two stress equations themselves. -/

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

variable (C : MultipletChart Z F)

variable {v : ℂ} (hv : v ≠ 0)
    (d : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      Z.shell.RootedGradient 1 C.primary v w)
    (d' : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      Z.shell.reflect.RootedGradient 1 C.secondary (conj v * Complex.I) w)

variable {U : SpinStress V} {κ : ℝ} {l : ℂ}
    (hp : StressPair F U κ)
    (hl : l = Complex.I ∨ l = -Complex.I)
    (χ : CompactTransfer) (hc : 0 ∉ tsupport χ.f)

include hv d d' hp hl hc in
theorem root_of_pair (μ ν ρ : Fin 4) :
    ShellEstimate J.interior Z.fields.vacuum 1 5 (3/2)
      (lowShell (Z.shell.read χ.test (C.full (cartesian (F.tensor U κ l) μ ν ρ)))) := by
  let K := (shellClass J.interior (Z.fields.vacuum : H) 1 5 (3/2)).comp
    ((Z.shell.read χ.test).comp C.full)
  apply shellClass_zero_iff.mp
  apply cartesian_zero K (F.tensor U κ l) _ μ ν ρ
  intro x y z
  apply hp.detects hl K _ _ x y z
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

variable [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    (B : SpinKinematics Z.action) (hb : C.axialCovariance B)
    (i : TripleIndex → ι)
    (matchTest : ∀ p, C.represents (i p) (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2))

include hb hv d d' hp hl matchTest in
theorem component_of_pair (hc : countableFields V) (p : TripleIndex) :
    ∃ R : ℝ, 0 ≤ R ∧
      (∀ E : ℝ, 0 < E → E ≤ 1/8 → ‖Z.tensorFamily i p E‖ ≤ R*E^5) ∧
      StrictVacuum (Z.tensorFamily i p) Z.fields.vacuum ∧
      ∀ E, 0 < E → E ≤ 1/8 → ∀ n : ℕ,
        ‖Z.shell.innerCut (Z.tensorFamily i p) E n‖ ≤ R*E^5*(1/2:ℝ)^(3*n) := by
  obtain ⟨μ,hμ,⟨D⟩⟩ := C.local_spectrum hc
  letI := hμ
  obtain ⟨R,hr,b,w⟩ := lowShell_estimates
    (root_of_pair C hv d d' hp hl centerRing centerRing_zero p.1 p.2.1 p.2.2)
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
      (by linarith [he.2]) (C.actions he.1.le) hp hl p.1 p.2.1 p.2.2]
  rw [mul_assoc (8/7) R (E^5)]
  exact u.tail tail b hr he hu n

end XuGap.NativeSchwartz
