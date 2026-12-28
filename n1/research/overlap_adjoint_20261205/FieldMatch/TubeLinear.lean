import TubeColumns

/-! # Bounded evaluation of current coefficients at every point of the tube -/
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



variable (C : MultipletChart Z₀ F) (φ : V) {z : Tube}

def tubeEvaluate (C : MultipletChart Z₀ F) (φ : V) (d : ℝ) (hz : tubeInside z) :
    TubeSlots →L[ℂ] Op H :=
  LinearMap.toContinuousLinearMap {
    toFun u := tubeMixed C (tubeCurrent F u) φ d z
    map_add' := by
      intro u w
      have ht (v : V) := (tube_cross_limit C v φ d hz).add (tube_cross_limit C φ v d hz)
      refine tendsto_nhds_unique (ht _) (((ht _).add (ht _)).congr' ?_)
      filter_upwards with e
      simp only [Pi.add_apply,map_add,mul_add,add_mul]
      abel
    map_smul' := by
      intro a u
      have ht (v : V) := (tube_cross_limit C v φ d hz).add (tube_cross_limit C φ v d hz)
      simp only [RingHom.id_apply]
      refine tendsto_nhds_unique (ht _) (((ht _).const_smul a).congr' ?_)
      filter_upwards with e
      simp only [Pi.smul_apply,Pi.add_apply,map_smul,mul_smul_comm,smul_mul_assoc,smul_add] }

theorem tube_evaluate (d : ℝ) (hz : tubeInside z) (u : TubeSlots) :
    tubeEvaluate C φ d hz u = tubeMixed C (tubeCurrent F u) φ d z := rfl

theorem tube_evaluate_current (d : ℝ) (hz : tubeInside z) (u : WeylPair) :
    tubeEvaluate C φ d hz (tubeWeights u) = tubeMixed C (F.rayCurrent u) φ d z := by
  rw [tube_evaluate,tube_current]

def tubeSample (C : MultipletChart Z₀ F) (φ : V) (d : ℝ) (x y : H)
    (b : TubeSlots) (t : ℝ) (v : Momentum) :=
  ⟪x,tubeMixed C (tubeCurrent F b) φ d (tubeRay t v) y⟫_ℂ

theorem tube_sample (d : ℝ) (x y : H) (b : TubeSlots) (t : ℝ) {v : Momentum} (hv : 0 < v 0) :
    tubeSample C φ d x y b t v =
      spinProbe x y (tubeEvaluate C φ d (tube_ray_inside t hv) b) := rfl

theorem tube_sample_diff (d : ℝ) (x y : H) (b : TubeSlots) (t : ℝ) {v : Momentum} (hv : 0 < v 0) :
    DifferentiableAt ℝ (tubeSample C φ d x y b t) v := by
  have h := (spinProbe x y).differentiableAt.comp (tubeRay t v)
    (tube_mixed_diff C (tubeCurrent F b) φ d (tube_ray_inside t hv))
  exact (h.restrictScalars ℝ).comp v (tubeRay t).differentiableAt

#print axioms XuGap.EnergyUnits.tube_evaluate
#print axioms XuGap.EnergyUnits.tube_evaluate_current
#print axioms XuGap.EnergyUnits.tube_sample
#print axioms XuGap.EnergyUnits.tube_sample_diff

end EnergyUnits
end XuGap
