import D4Bridge.FiniteOrbitGap
import D4Bridge.CountableShears

/-! A countable family of finite-dimensional spaces for each upper orbit suffices, with the original group and physical smooth domain. -/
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
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    (par : testParity C) (det : slotDetection C) (cover : pointLabels C)
    (d : B.chargeLaw) (cen : gradedCenter B)
    (test : threeTransforms C B)
variable {Ω E₀ E₁ I : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [FiniteDimensional ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    {D : AngularExpansion Ω E₀ E₁} {P : Separated I V} {S : DottedSpin V WeylPair}
    {K : UnitGradient D S P (H →L[ℂ] H)} {L : FinitePart}
    {s one : V} {v : ℂ} {w : Momentum} {x : Spatial}
    {E W I' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]

variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    (fact : spinFactors B (pointAction par det cover))
    (ct : countableShears B (pointAction par det cover))
    (k : C.realTests) (hv : v ≠ 0)
    {κ : ℝ} (hk : κ ≠ 0)

include k hv hk in
theorem gap_of_countable_orbits
    (unit : ScalarIdentity F one) (hn : C.normalizedUnit one)
    (scalar : PointScalar F s)
    (hz : C.point s Z.fields.vacuum Z.fields.vacuum = v)
    (lines :
      let cts := upper_continuous par det cover fact ct
      let fin := finite_full_orbit (upper_finite par det cover fact ct) fact
      let root := finite_shear fact cts fin
      let poly := diagonal_of_shear par det cover root
      let h := (three_iff_laws par det cover poly).mp test
      let q := recovered_law par det cover poly h.2
      let A := observedSpin par det cover d cen h.1 q.1 q.2
      let p : A.tensorFields := orbit_fields par det (orbit_uniform (point_closed cover) poly)
      ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      ∃ (D : AngularExpansion Ω E₀ E₁) (S : DottedSpin V WeylPair) (P : Separated I V)
        (K : UnitGradient D S P (H →L[ℂ] H)) (L : FinitePart) (n : ℕ)
        (a : CommonCollision A K L one v),
        (let x := (1/2:ℝ) • spatialPart w
         ∀ j, WilsonAlong J n (K.ray (spinUnit j))
           (C.logN x s (F.oneForm (spaceVector x) (spinUnit j)))) ∧ a.rays p w s)
    (charge : weakNormalization C κ) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ q ∈ jointSupport J.μ, q = 0 ∨ e^2 ≤ q.1^2 - ‖q.2‖^2 := by
  exact gap_of_finite_orbits par det cover d cen test fact (upper_continuous par det cover fact ct)
    (finite_full_orbit (upper_finite par det cover fact ct) fact) k hv hk unit hn scalar hz
    lines charge

#print axioms XuGap.NativeSchwartz.gap_of_countable_orbits
end XuGap.NativeSchwartz
