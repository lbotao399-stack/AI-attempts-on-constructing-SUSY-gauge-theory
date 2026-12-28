import EuclideanPair

/-!
# The unshifted finite part in the physical vacuum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {φ one : V} {C : MultipletChart Z F}

theorem euclidean_limit (same : q.physical = Z.fields.susy)
    (C : MultipletChart Z F) (h : PointScalar F φ) (x : FourMomentum) :
    Tendsto (euclidean_pair C φ x) atTop (𝓝 ((C.point φ Z.fields.vacuum Z.fields.vacuum)^2)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with e he
  exact (euclidean_value (P := P) q same C h x he).symm

variable {I Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {T : Separated I Y} {S : DottedSpin Y UniformGradient.Z}
    {fp : FinitePart} {ξ : ℂ} {Ω : Type*} [MeasurableSpace Ω]

def vacuum_test (C : MultipletChart Z F) (φ : V) (μ : Measure Ω)
    (x : ℝ → Ω → FourMomentum) (a : ℝ → ℂ) : Prop :=
  Tendsto (fun t => a t - ∫ w, limUnder atTop (euclidean_pair C φ (x t w)) ∂μ)
    atTop (𝓝 0)

theorem vacuum_test_limit (same : q.physical = Z.fields.susy)
    (h : PointScalar F φ) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : ℝ → Ω → FourMomentum} {a : ℝ → ℂ} (r : vacuum_test C φ μ x a) :
    Tendsto a atTop (𝓝 ((C.point φ Z.fields.vacuum Z.fields.vacuum)^2)) := by
  have lim (t : ℝ) :
      (∫ w, limUnder atTop (euclidean_pair C φ (x t w)) ∂μ) =
        (C.point φ Z.fields.vacuum Z.fields.vacuum)^2 := by
    apply euclidean_mean (P := P) q same C h μ (x t)
    filter_upwards with w
    have u := euclidean_limit (P := P) q same C h (x t w)
    rw [u.limUnder_eq]
    exact u
  unfold vacuum_test at r
  simp_rw [lim] at r
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_eq_norm,norm_zero] using r.norm

theorem physical_coefficient (same : q.physical = Z.fields.susy)
    (h : PointScalar F φ) (k : ScalarIdentity F one) (hn : C.normalizedUnit one)
    (Φ : AngularWord T Unit) (j : I) (embed : Y →ₗ[ℂ] V)
    (ev : ∀ y, T.eval j y = C.point (embed y) Z.fields.vacuum Z.fields.vacuum)
    (z : WeylPair) (v e : Y) (ident : embed e = one)
    (charge : embed (S.q v) = F.rightHook.q z (embed v))
    (eq : Φ.part fp () - ξ • e = S.q v)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x : ℝ → Ω → FourMomentum}
    (r : vacuum_test C φ μ x (Φ.test () j)) :
    (C.point φ Z.fields.vacuum Z.fields.vacuum)^2 = ξ := by
  have a := vacuum_test_limit (P := P) q same h r
  exact (fp.limit a).symm.trans (scalar_constant k hn Φ j embed ev z v e ident charge eq)

#print axioms XuGap.EnergyUnits.euclidean_limit
#print axioms XuGap.EnergyUnits.vacuum_test_limit
#print axioms XuGap.EnergyUnits.physical_coefficient
end EnergyUnits
end XuGap
