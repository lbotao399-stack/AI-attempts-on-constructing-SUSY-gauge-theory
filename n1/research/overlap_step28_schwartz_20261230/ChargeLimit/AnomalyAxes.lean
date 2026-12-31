import ChargeLimit.AnomalySpin
import ChargeLimit.AnomalyVelocity
import ChargeLimit.AxisDirection

/-! Rotate the infinitesimal generator using the actual spin lift
of a spatial unit vector, with no choice of continuous section. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}
variable {C : Form}
open Ordered Frames
open Rotation
variable {A : Spin}

lemma spatial_lift (hi : i ≠ 3) : ∃ A : Spin, SpatialSpin A ∧ L A (e 2) = e i := by
  obtain ⟨A,hA,he⟩ := polar_reach (e i)
  have h : Rotation.polar (Rotation.radius (e i)) (e i 3) = e 2 := by
    have hr : Rotation.radius (e i) = 1 := by
      fin_cases i <;> simp [Rotation.radius,e] at hi ⊢
    rw [hr]
    ext j
    fin_cases j <;> simp [Rotation.polar,e,Ne.symm hi]
  rw [h] at he
  exact ⟨A,hA,he⟩

lemma axis_component (hi : i ≠ 3) (u : X) : lorentzForm u (e i) = -u i := by
  simp [e,lorentzForm,metric,hi]

lemma move_velocity (hi : i ≠ 3) (hA : SpatialSpin A) (he : L A (e 2) = e i)
    (u : X) : L A (velocity 2 u) = velocity i (L A u) := by
  have h := Frames.bilinear A u (e 2)
  rw [he,axis_component hi,axis_component (by decide : (2:Fin 4) ≠ 3),neg_inj] at h
  rw [velocity,velocity,map_add,map_smul,map_smul,hA.time,h,he,show L A (e 3) = e 3 from hA]

lemma move_generator (hi : i ≠ 3) (hA : SpatialSpin A) (he : L A (e 2) = e i)
    (f : Test) : boostField 2 (spinPull A f) = spinPull A (boostField i f) := by
  ext u
  have hd := ((f.smooth 1).differentiable (by simp) (L A u)).hasFDerivAt.comp u
    (L A).toContinuousLinearMap.hasFDerivAt
  rw [boostField_eq,spinPull_eq,boostField_eq,← move_velocity hi hA he]
  exact congrArg (fun z : X →L[ℝ] ℂ => z (velocity 2 u)) hd.fderiv

end ChargeLimit.Anomaly
