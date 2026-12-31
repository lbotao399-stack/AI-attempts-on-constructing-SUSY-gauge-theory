import ChargeLimit.AnomalyAxes
import ChargeLimit.AnomalyBoostTwo
import ChargeLimit.AnomalyEuler
import ChargeLimit.AnomalyCentered

/-! The necessary differential equation for a supersymmetric
sector in which the second column is separately conserved. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}
variable {C : Form}
open Ordered Frames

theorem boost_invariant (W : IsWightman R) : Boosts (corr W) := by
  intro i hi
  obtain ⟨B,hB,he⟩ := spatial_lift hi
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro g
  have h := boost_two W (spinPull B f) (spinPull B g)
  rw [move_generator hi hB he,move_generator hi hB he,corr_spin,corr_spin] at h
  exact h

theorem conserved_scale (W : IsWightman R) (A : Supersymmetry R) (h : conserved R 0 1) :
    E (E (corr W)) + (14 : ℝ) • E (corr W) + (48 : ℝ) • corr W = 0 :=
  scale_equation (translation_invariant W) (boost_invariant W) (wave W A h)

end ChargeLimit.Anomaly
