import AxisMatch
import DottedMatch

/-!
# Covariance of the motion and equality of the compressed Hamiltonians
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι}
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)

theorem energy_match (same : q.physical = Z.fields.susy) {e : ℝ} (he : 0 ≤ e) :
    s.HP e = J.HP e := by
  have cut := q.cut
  rw [same] at cut
  have c := cut_unique cut Z.energy he
  have a (v : J.resolution.smooth) : s.HP e v = J.HP e v := by
    rw [s.HP_apply he]
    refine (s.cut.reduce e he v).symm.trans ?_
    rw [c,← q.time,same,(Z.generators 0).energy e he]
  apply ContinuousLinearMap.ext
  intro v
  apply tendsto_nhds_unique (((s.HP e).continuous.tendsto v).comp (s.exhaust v))
  refine (((J.HP e).continuous.tendsto v).comp (s.exhaust v)).congr' ?_
  exact Eventually.of_forall fun n => (a (s.cut.core (Nat.cast_nonneg n) v)).symm

theorem common_gap (same : q.physical = Z.fields.susy) {d : ℝ} (hd : 0 < d)
    (hz : s.HP d = 0) :
    J.HP d = 0 ∧
    LinearMap.range (J.cut d).toLinearMap =
      Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
    ∀ p ∈ jointSupport J.μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2 := by
  rw [energy_match q same hd.le] at hz
  exact ⟨hz,Z.vacuum_range_mass hd hz⟩

variable [MeasurableSpace L] {B : SpinKinematics Z.action} {T : SL2 → H ≃ₗᵢ[ℂ] H}

theorem motion_match (same : q.physical = Z.fields.susy) (spin : spinMatch B T)
    (h : SL2) (x : Spacetime) (v : H) :
    m.U x (T h v) = T h (m.U (spinTest h x) v) := by
  obtain ⟨r,mat,act⟩ := spin h
  obtain ⟨w,rfl⟩ : ∃ w, coordinates (Z.action.position r w) = x := by
    obtain ⟨t,rfl⟩ := coordinates.surjective x
    obtain ⟨w,rfl⟩ := (Z.action.position r).surjective t
    exact ⟨w,rfl⟩
  rw [position_match mat,act,act,translation_match q same,translation_match q same,← map_neg]
  exact Z.action.covariant r (-w) v

#print axioms XuGap.EnergyUnits.energy_match
#print axioms XuGap.EnergyUnits.common_gap
#print axioms XuGap.EnergyUnits.motion_match
end EnergyUnits
end XuGap
