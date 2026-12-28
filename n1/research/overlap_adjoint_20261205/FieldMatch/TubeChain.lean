import TubeSamples

/-! # Complex and real chain rules on the two sides of spin covariance -/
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

theorem tube_chain {P : Tube → ℂ} {L : Momentum →L[ℝ] Tube} {w : Momentum}
    {k : ℂ} {γ : ℝ → Tube} (hp : DifferentiableAt ℂ P (L v))
    (h₀ : γ 0 = L v) (hγ : HasDerivAt γ (k • L w) 0) :
    HasDerivAt (fun s => P (γ s)) (k * fderiv ℝ (fun a => P (L a)) v w) 0 := by
  have ht := hp.hasFDerivAt.restrictScalars ℝ
  have g := (ht.comp v L.hasFDerivAt).fderiv
  have d := ht.comp_hasDerivAt_of_eq 0 hγ h₀.symm
  change HasDerivAt (P ∘ γ) (k * fderiv ℝ (P ∘ L) v w) 0
  rw [g,ContinuousLinearMap.comp_apply]
  change HasDerivAt (P ∘ γ) (fderiv ℂ P (L v) (k • L w)) 0 at d
  rw [map_smul,smul_eq_mul] at d
  exact d

omit [MeasurableSpace G] in
theorem tube_sample_chain (C : MultipletChart Z₀ F) (φ : V) (d : ℝ) (u : WeylPair)
    (x y : H) (t : ℝ) (hv : 0 < v 0) {i j : Fin 4} {a b c k : ℂ}
    (vel : tubeVelocity (spinSlope a b c) t v = k • tubeRay t (tubePlane i j v)) :
    HasDerivAt (fun s => spinProbe x y
      (tubeMixed C (F.rayCurrent u) φ d (tubePull (spinArc a b c s) t v)))
      (k * fderiv ℝ (tubeSample C φ d x y (tubeWeights u) t) v (tubePlane i j v)) 0 := by
  have hp := (spinProbe x y).differentiableAt.comp (tubeRay t v)
    (tube_mixed_diff C (F.rayCurrent u) φ d (tube_ray_inside t hv))
  have h := tube_pull_deriv a b c t v
  rw [vel] at h
  unfold tubeSample
  rw [tube_current]
  exact tube_chain (P := spinProbe x y ∘ tubeMixed C (F.rayCurrent u) φ d)
    hp (by rw [spin_arc_start,tube_pull_one]) h

omit [CompleteSpace H] in
theorem tube_inner_chain (E : TubeSlots →L[ℂ] Op H)
    {X Y : ℝ → H} {b : ℝ → TubeSlots} {a : TubeSlots}
    (hx : HasDerivAt X x 0) (hy : HasDerivAt Y y 0) (ha : HasDerivAt b a 0) :
    HasDerivAt (fun s => ⟪X s,E (b s) (Y s)⟫_ℂ)
      (⟪X 0,E a (Y 0)⟫_ℂ + ⟪X 0,E (b 0) y⟫_ℂ + ⟪x,E (b 0) (Y 0)⟫_ℂ) 0 := by
  let U := (ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).comp (E.restrictScalars ℝ)
  have h := hx.inner ℂ ((U.hasFDerivAt.comp_hasDerivAt 0 ha).clm_apply hy)
  rw [inner_add_right] at h
  exact h

omit [MeasurableSpace G] in
theorem tube_turned_chain (C : MultipletChart Z₀ F) (φ : V) (d : ℝ) (u : WeylPair)
    (unit : ∀ v, T 1 v = v) {a b c : ℂ} {x' y' : H} {l : TubeSlots}
    (hx : HasDerivAt (fun s => T (spinArc a b c s) x) x' 0)
    (hy : HasDerivAt (fun s => T (spinArc a b c s) y) y' 0)
    (hl : HasDerivAt (fun s => tubeWeights (tubeColumn (spinArc a b c s) u)) l 0)
    (t : ℝ) (hv : 0 < v 0) :
    HasDerivAt (fun s => tubeSample C φ d (T (spinArc a b c s) x) (T (spinArc a b c s) y)
      (tubeWeights (tubeColumn (spinArc a b c s) u)) t v)
      (tubeSample C φ d x y l t v + tubeSample C φ d x y' (tubeWeights u) t v +
       tubeSample C φ d x' y (tubeWeights u) t v) 0 := by
  have h := tube_inner_chain (tubeEvaluate C φ d (tube_ray_inside t hv)) hx hy hl
  rw [spin_arc_start,unit,unit,tube_column_one] at h
  exact h

#print axioms XuGap.EnergyUnits.tube_chain
#print axioms XuGap.EnergyUnits.tube_sample_chain
#print axioms XuGap.EnergyUnits.tube_inner_chain
#print axioms XuGap.EnergyUnits.tube_turned_chain

end EnergyUnits
end XuGap
