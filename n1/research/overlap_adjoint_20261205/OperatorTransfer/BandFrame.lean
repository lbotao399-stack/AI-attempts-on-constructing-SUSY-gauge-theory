import PhysicalSector
import ColumnPacket
import LocalBounds.SpinBoost

/-!
# The physical translation orbit in the boosted band

The two external contractions contain only the original low
projection and the unitary spin action.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

open Compose SpatialInsertion

theorem physical_pull (T : Spatial ≃ₗᵢ[ℝ] Spatial) {n : Spatial}
    (hn : ‖n‖ = 1) {u : ℝ} (hu : 0 < u) (r : ℝ) (y : Spatial) :
    coordinates (pull T n u r y) =
      r • spinTest (Compose.spinBoost n u) (merge (0,T y)) := by
  rw [← map_smul,← map_smul,spin_boost_test hn hu]
  rw [Prod.smul_mk,smul_zero]
  unfold pull four
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem orbit_matrix (m : Motion s) (A : Point s) (he : 0 < e) (x : Spacetime) (v w : H) :
    ⟪v,(m.tr e).orbit (A.block e) x w⟫_ℂ =
      A.form (m.move x (s.cut.core he.le v)) (m.move x (s.cut.core he.le w)) := by
  rw [Translations.orbit,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.adjoint_inner_left,A.matrix he]
  have l : s.cut.core he.le (ContinuousLinearMap.adjoint ((m.tr e).L x) v) =
      m.move x (s.cut.core he.le v) := Subtype.ext (m.left e he x v)
  have r : s.cut.core he.le ((m.tr e).R x w) =
      m.move x (s.cut.core he.le w) := Subtype.ext (m.right e he x w)
  rw [l,r]

theorem between (m : Motion s) (A : Point s) (he : 0 < e)
    (V : H ≃ₗᵢ[ℂ] H) (hV : ∀ w, s.P 1 (V (s.P e w)) = V (s.P e w))
    (f : Spacetime → Spacetime) (move : ∀ x w, m.U x (V w) = V (m.U (f x) w))
    (a : ℂ) (weight : ∀ u v u' v' : D, V u = (u':H) → V v = (v':H) →
      A.form u v = a * A.form u' v') (x : Spacetime) :
    let W := V.toContinuousLinearEquiv.toContinuousLinearMap * s.P e
    (m.tr e).orbit (A.block e) (f x) =
      a • (ContinuousLinearMap.adjoint W * (m.tr 1).orbit (A.block 1) x * W) := by
  intro W
  ext w
  apply ext_inner_left ℂ
  intro v
  rw [orbit_matrix m A he,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,inner_smul_right,ContinuousLinearMap.adjoint_inner_right,
    orbit_matrix m A zero_lt_one]
  have step (z : H) : V (m.move (f x) (s.cut.core he.le z)) =
      (m.move x (s.cut.core zero_le_one (W z)) : H) := by
    change V (m.U (f x) (s.P e z)) = m.U x (s.P 1 (V (s.P e z)))
    rw [hV,move]
  exact weight _ _ _ _ (step _) (step _)

theorem contractions (s : Sector D) (he : 0 < e) (V : H ≃ₗᵢ[ℂ] H) :
    let W := V.toContinuousLinearEquiv.toContinuousLinearMap * s.P e
    ‖ContinuousLinearMap.adjoint W‖ ≤ 1 ∧ ‖W‖ ≤ 1 := by
  intro W
  have h : ‖W‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖V (s.P e z)‖ ≤ 1*‖z‖
    rw [V.norm_map]
    exact (s.P e).le_of_opNorm_le (s.cut.contract _ he.le) z
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact ⟨h,h⟩

theorem scaled_motion (m : Motion s) (hr : 0 < r) (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (move : ∀ h x w, m.U x (T h w) = T h (m.U (spinTest h x) w)) (h : SL2)
    (x : Spacetime) (w : H) :
    (motion m hr).U x (T h w) = T h ((motion m hr).U (spinTest h x) w) := by
  change m.U (r • x) (T h w) = T h (m.U (r • spinTest h x) w)
  rw [move,map_smul]

#print axioms XuGap.EnergyUnits.physical_pull
#print axioms XuGap.EnergyUnits.orbit_matrix
#print axioms XuGap.EnergyUnits.between
#print axioms XuGap.EnergyUnits.contractions
#print axioms XuGap.EnergyUnits.scaled_motion
end EnergyUnits
end XuGap
