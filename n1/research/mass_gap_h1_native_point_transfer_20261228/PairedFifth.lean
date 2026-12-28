import D4Bridge.GradientGap

/-! Run the fifth-order estimate from FifthCurl and CurlGap using just the two measured stress equations. -/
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


variable {U : SpinStress V} {κ : ℝ} {l : ℂ}
    (hp : StressPair F U κ)
    (hl : l = Complex.I ∨ l = -Complex.I)

omit [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
  [LocallyCompactSpace Λ] [SecondCountableTopology Λ] in
include hp hl in
theorem fifth_of_pair
    (hr : ∀ z : WeylPair, curlSmall C (F.rightHook.currentCurl z))
    (hl' : ∀ z : WeylPair, curlSmall C (F.leftHook.currentCurl z))
    (μ ν ρ : Fin 4) :
    cartesian (F.tensor U κ l) μ ν ρ ∈ fifthSpace C := by
  let L := (fifthSpace C).mkQ
  apply (Submodule.Quotient.mk_eq_zero (fifthSpace C)).mp
  apply cartesian_zero L (F.tensor U κ l) _ μ ν ρ
  intro x y z
  apply hp.detects hl L _ _ x y z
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

variable (i : TripleIndex → ι)
    (matchTest : ∀ p, C.represents (i p) (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2))
    (w : WardLocality Z.fields)
    (r : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 → sharpGradient Z.shell C.primary v w)
    (r' : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      sharpGradient Z.shell.reflect C.secondary (conj v * Complex.I) w)

include hb hv d d' hp hl matchTest w r r' in
theorem small_of_pair : Z.smallTensor i := by
  have s := fixed_chiral C hv r r'
  intro δ hδ
  have bound (p : TripleIndex) :
      ∀ᶠ E in 𝓝[>] (0:ℝ), ‖Z.tensorFamily i p E‖ ≤ δ*E^5 := by
    have q := fifth_of_pair C hp hl
      (fun z => (core_curl_criterion C B hb hv d d' w z).1.mp (s z).1)
      (fun z => (core_curl_criterion C B hb hv d d' w z).2.mp (s z).2) p.1 p.2.1 p.2.2
    change Tendsto (fun E : ℝ => ‖C.full (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2) E‖ / E^5)
      (𝓝[>] 0) (𝓝 0) at q
    filter_upwards [low_energy,q.eventually (gt_mem_nhds hδ)] with E he hE
    rw [show Z.tensorFamily i p = _ from (C.read_origin (matchTest p)).symm]
    exact (div_le_iff₀ (pow_pos he.1 5)).mp (le_of_lt hE)
  filter_upwards [eventually_all.mpr bound] with E he
  exact Finset.sup'_le _ _ (fun p _ => he p)

#print axioms XuGap.NativeSchwartz.fifth_of_pair
#print axioms XuGap.NativeSchwartz.small_of_pair
end XuGap.NativeSchwartz
