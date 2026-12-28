import XuGap.ChartSpin
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# The common-sector implication with the two circle estimates outstanding

The spectral theorem is used in multiplication form. The group,
its spin lift and the transformation of the axial current are
continuum symmetry data. Haar measure, the cutoff vacuum densities,
the spin cover and the timelike projection are now supplied here.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}

    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {μ : Measure Momentum}
    [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    [SigmaFinite μ] (C : MultipletChart Z F) (D : SpectralCoordinates J μ Y C.vacuumScope)
    (B : SpinKinematics Z.action) (hb : C.axialCovariance B)

variable {v : ℂ} {S : ℝ} {O W : Type} [Ring O] [Algebra ℂ O]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hv : v ≠ 0)
    (d : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      CircleData O W Z.shell S C.primary v w)
    (d' : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      CircleData O W Z.shell.reflect S C.secondary (conj v) w)

variable {U : SpinStress V} {κ : ℝ} {l : ℂ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (h : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (hl : l = Complex.I ∨ l = -Complex.I)
    (hs : 1 ≤ S)
    (i : TripleIndex → ι)
    (matchTest : ∀ p, C.represents (i p) (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2))

include D hb hv d d' h ht hk ha hl hs matchTest in
theorem MultipletChart.gap_of_circles (loc : OperatorLocality Z.fields)
    (ward : WardLocality Z.fields) (hi : ∀ p, Z.fields.conjugate (i p) = i p)
    (stress : StressSystem Z.fields i) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  exact C.gap hv d d' h ht hk ha hl hs (C.cover D B hb) Measure.haar
    (C.resolution D) i matchTest loc ward hi stress

#print axioms XuGap.MultipletChart.gap_of_circles

end XuGap
