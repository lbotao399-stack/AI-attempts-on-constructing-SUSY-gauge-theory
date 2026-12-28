import TubeFinite
import TubeTurns

/-! # Pulling each coefficient back to the same physical current and external band -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400

open Metric Compose UniformGradient
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {d e r k : ℝ}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {G ι : Type} [Group G] [TopologicalSpace G]
    {Z₀ : ContinuumSector J G ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C : MultipletChart Z₀ F} {x y : H}



open Matrix
open scoped MatrixGroups ContDiff
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul

variable [MeasurableSpace G] {B₀ : SpinKinematics Z₀.action}
    {R₀ : SpinSlots 1 5 →ₗ[ℂ] V} {T : SL2 → H ≃ₗᵢ[ℂ] H} {h : SL2} {g : G}

variable {φ : V} {u : WeylPair} {z : UniformGradient.Z} {v : Momentum} {n : ℕ}
    (A : SpinMultiplet C B₀ R₀)

theorem tube_spin (invar : ∀ r, A.act r φ = φ) (spin : spinMatch B₀ T)
    (u : WeylPair) (t : ℝ) (hv : 0 < v 0) (hz : tubeInside (tubePull h t v))
    (hx : J.cut d x = x) (hy : J.cut d y = y)
    (hx' : J.cut d (T h x) = T h x) (hy' : J.cut d (T h y) = T h y) :
    spinProbe x y (tubeMixed C (F.rayCurrent u) φ d (tubePull h t v)) =
      tubeSample C φ d (T h x) (T h y) (tubeWeights (tubeColumn h u)) t v := by
  obtain ⟨g,mat,act⟩ := spin h
  have f := A.point g (F.rayCurrent u)
  have s := A.point g φ
  rw [A.current,mat] at f
  rw [invar] at s
  rw [act] at hx' hy'
  rw [spinProbe_eval,tubeSample,tube_current,tubeColumn,act,act]
  exact tube_mixed_covariance f s hz (tube_ray_inside t hv)
    (tube_pull_match mat t v) hx hx' hy hy'

theorem tube_rotated_sample (invar : ∀ r, A.act r φ = φ) (spin : spinMatch B₀ T)
    (z : UniformGradient.Z) (r : SU2) (hx : J.cut d x = x) (hy : J.cut d y = y)
    (t : ℝ) (hv : 0 < v 0) :
    spinProbe ((T r.val).symm x) ((T r.val).symm y) (cap_product C φ z d t (tubeTurn r v)) =
      tubeSample C φ d x y (tubeOrbit (components (bar z)) r) t v := by
  have hi : 0 < tubeTurn r v 0 := by
    change 0 < spinCoordinates r.val v 0
    rw [tube_turn_time]
    exact hv
  have h : 0 < (ordered_coordinates t (tubeTurn r v)).1 := by
    rw [ordered_components]
    exact mul_pos (Real.exp_pos _) hi
  have p : tubeInside (tubePull r.val t v) := by
    rw [tube_turn_pull]
    exact tube_ray_inside t hi
  have g (a : H) (ha : J.cut d a = a) :
      J.cut d ((T r.val).symm a) = (T r.val).symm a := by
    apply (T r.val).injective
    rw [← tube_turn_cut spin r,(T r.val).apply_symm_apply,ha]
  have f := tube_spin A invar spin (components (bar z)) t hv p (g _ hx) (g _ hy)
    (by rw [(T r.val).apply_symm_apply,hx]) (by rw [(T r.val).apply_symm_apply,hy])
  rw [tube_turn_pull,(T r.val).apply_symm_apply,(T r.val).apply_symm_apply] at f
  change spinProbe _ _ (tubeMixed C _ _ _ (tubePosition (ordered_coordinates t (tubeTurn r v)))) = _ at f
  rw [tube_mixed_slice C _ _ d h] at f
  exact f

#print axioms XuGap.EnergyUnits.tube_spin
#print axioms XuGap.EnergyUnits.tube_rotated_sample

end EnergyUnits
end XuGap
