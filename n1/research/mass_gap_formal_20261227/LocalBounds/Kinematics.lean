import LocalBounds.PositiveChart
import LocalBounds.PhysicalProjection
import LocalBounds.RotationRepresentation
import LocalBounds.SpinPhysical

/-!
# Kinematics on the intrinsic joint spectrum

One spin representation supplies boosts and rotations. All spectral
measures and projections in the conclusion are functions of U alone.
The operators paired with them are the given bounded compressions.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix MatrixGroups ComplexConjugate InnerProductSpace
namespace XuGap
open Spectral Compose
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {e : Continuum.Grading s}

theorem Compose.physical_spectrum (q : Continuum.Charges g e) (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v)) :
    (∀ v, translationLaw m v (physicalMeasure m v)) ∧
    (∀ v K, MeasurableSet K → physicalMeasure m v K =
      ENNReal.ofReal (‖physicalProj m K v‖^2)) ∧
    (∀ d, 0 ≤ d → s.P d = physicalProj m (low d)) ∧
    (∀ d, 0 < d → ∀ v, (∫⁻ p in low d, ENNReal.ofReal p.1 ∂physicalMeasure m v) =
      ENNReal.ofReal (⟪v,s.HP d v⟫_ℂ).re) ∧
    (∀ p ∈ jointSupport (physicalMeasure m), ‖p.2‖ ≤ p.1) ∧
    (∀ h : SU2, ∀ v K, MeasurableSet K →
      physicalProj m K (T h.val v) = T h.val (physicalProj m (turn (rotate h) ⁻¹' K) v)) ∧
    (∀ n : Spatial, ‖n‖ = 1 → ∀ u, 0 < u → ∀ v K, MeasurableSet K →
      physicalProj m K (T (spinBoost n u) v) =
      T (spinBoost n u) (physicalProj m (boost n u ⁻¹' K) v)) ∧
    (∀ K, MeasurableSet K → ∀ d (hd : 0 ≤ d),
      (∀ i, Commute (physicalProj m K) (q.physical.cutQ q.cut hd i) ∧
            Commute (physicalProj m K) (q.physical.cutBar q.cut hd i)) ∧
      (∀ i, Commute (physicalProj m K) (s.right hd (g.π i)))) := by
  obtain ⟨X,ms,η,S,action⟩ := charged_model q
  let B := spinBoosts action T unit mul strong motion
  let R := spinRotations action T unit mul strong motion
  rw [physical_measure action]
  refine ⟨model_law action,?_,fun d hd => physical_proj_cut g B action hd,?_,
    B.future,?_,?_,fun K hK d hd =>
      ⟨physical_proj_charge q B action hK hd,physical_proj_momentum g B action hK hd⟩⟩
  · intro v K hK
    rw [physical_projection action hK,S.mass v hK]
  · intro d hd v
    rw [physical_energy g B action hd]
    exact S.spectral d v
  · intro h v K hK
    have ht : Measurable (turn (rotate h)) :=
      (continuous_fst.prodMk ((rotate h).continuous.comp continuous_snd)).measurable
    rw [physical_projection action hK,physical_projection action (ht hK)]
    exact R.projection h v hK
  · intro n hn u hu v K hK
    have hb : Continuous (boost n u) := by unfold boost; fun_prop
    rw [physical_projection action hK,physical_projection action (hb.measurable hK)]
    exact B.projection hn hu v hK

#print axioms XuGap.Compose.physical_spectrum
end XuGap
