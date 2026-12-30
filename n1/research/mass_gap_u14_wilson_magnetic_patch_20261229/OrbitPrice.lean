import WilsonPatch.LoopFrame
import WilsonPatch.FrameBound

/-!
# The actual periodic Wilson gauge integral with the unmodified collar
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open scoped Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 Mat2 fundamental traceReal
  cutoffBump collar gaugeHaar linkMeasure plaquetteWeight)
open XuGap.ActualU1GaugeAdmissionU01 (fund_norm_one fundamental_chord_sq fund_inv fund_mul)
open XuGap.ActualU1GaugeContinuityU01 (fundamental_continuous cutoffBump_continuous)
open XuGap.ActualU2GaugeMass (collar_identity_positive)


open Finset
open XuGap.ActualFiniteSU2OverlapU01 (gaugeDensity)
open XuGap.ActualU1GaugeContinuityU01 (gaugeDensity_continuous)
open XuGap.ActualU2GaugeMass (gauge_density_nonnegative)
variable {n : ℕ} [NeZero n] {β δ : ℝ}

theorem joint_lower (w : Twist n) (c : CollarConstant) (h : 0 ≤ β)
    (t : c.κ * δ^2 ≤ 1) (A : Config n)
    (a : ∀ f : Face n, f.2.1 < f.2.2 → chord (route w f A) ≤ δ) :
    rate c β δ ^ (6*n^4) ≤ jointGauge w β A := by
  let v (f : Face n) := uniformPlane (rate c β δ) f.2.1 f.2.2
  have b : (∏ f : Face n, v f) = rate c β δ ^ (6*n^4) := by
    rw [Fintype.prod_prod_type]
    simp_rw [Fintype.prod_prod_type (α₁:=Fin 4) (α₂:=Fin 4)]
    exact planes _
  rw [←b]
  apply Finset.prod_le_prod
  · intro f _
    unfold v uniformPlane
    split
    · exact (rate_pos _ _ _).le
    · exact zero_le_one
  intro f _
  unfold v smoothed uniformPlane
  split
  · next p => exact lower_plane c h t _ (a f p)
  · exact le_rfl

def gaugeMass (β : ℝ) (n : ℕ) [NeZero n] :=
  ∫ A : Config n, gaugeDensity β A ∂linkMeasure n

def orbitFloor (c : CollarConstant) (β : ℝ) (n q : ℕ) :=
  rate c β (32/(q:ℝ)) ^ (6*n^4) * linkPrice q ^ (3*n^4+1)

theorem orbit_pos (c : CollarConstant) (β : ℝ) (n q : ℕ) : 0 < orbitFloor c β n q :=
  mul_pos (pow_pos (rate_pos _ _ _) _) (pow_pos (link_price_pos _) _)

theorem physical_lower (c : CollarConstant) (h : 0 ≤ β) (n q : ℕ) [NeZero n] (p : 0 < q)
    (t : c.κ * (32/(q:ℝ))^2 ≤ 1) :
    orbitFloor c β n q ≤ gaugeMass β n := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure;infer_instance
  have u : Integrable (gaugeDensity β) (linkMeasure n) :=
    (gaugeDensity_continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine orbit_mass 1 1 u (gauge_density_nonnegative β)
    (pow_pos (rate_pos _ _ _) _).le q p ?_
  intro A g z
  rw [←unseamed]
  refine joint_lower _ c h t A ?_
  intro f _
  rw [show 32/(q:ℝ) = 4*(8/(q:ℝ)) by ring]
  exact plain_shell A g z f

theorem two_sided (c : CollarConstant) (h : 0 ≤ β) (n q : ℕ) [NeZero n] (p : 0 < q)
    (t : c.κ * (32/(q:ℝ))^2 ≤ 1) :
    0 < orbitFloor c β n q ∧ orbitFloor c β n q ≤ gaugeMass β n ∧
      gaugeMass β n ≤ baseline β n * polarGain β n :=
  ⟨orbit_pos _ _ _ _,physical_lower c h n q p t,physical_price c h n⟩

#print axioms XuGap.MagneticGrid.WilsonPatch.joint_lower
#print axioms XuGap.MagneticGrid.WilsonPatch.gaugeMass
#print axioms XuGap.MagneticGrid.WilsonPatch.orbitFloor
#print axioms XuGap.MagneticGrid.WilsonPatch.orbit_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.physical_lower
#print axioms XuGap.MagneticGrid.WilsonPatch.two_sided

end XuGap.MagneticGrid.WilsonPatch
