import TubeCovariance

/-! # The exact spin pullback of the Euclidean tube exponent -/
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

def spinCoordinates (h : SL2) : Momentum ≃L[ℝ] Momentum :=
  (coordinates.trans (spinTest h)).trans coordinates.symm

theorem spin_coordinates_one (v : Momentum) : spinCoordinates 1 v = v := by
  change coordinates.symm (spinPull 1 (coordinates v)) = v
  rw [spin_pull_one,coordinates.symm_apply_apply]

theorem spin_coordinates_pair (mat : B₀.matrix g = (↑(h⁻¹) : Mat2)ᵀ.mulVecLin)
    (v : Momentum) (p : FourMomentum) :
    ⟪spinCoordinates h v,jointVector p⟫_ℝ = ⟪v,jointVector (Z₀.action.momentum g p)⟫_ℝ := by
  obtain ⟨w,rfl⟩ := (Z₀.action.position g).surjective v
  have e : spinCoordinates h (Z₀.action.position g w) = w := by
    change coordinates.symm (spinTest h (coordinates (Z₀.action.position g w))) = w
    rw [position_match mat,coordinates.symm_apply_apply]
  rw [e]
  apply timePhase_injective
  funext t
  have m := Z₀.action.dual g (t • w) p
  rw [map_smul,← scaled_phase,← scaled_phase] at m
  simp only [offsetPhase,real_inner_smul_right] at m
  simp only [timePhase]
  exact m.symm

def tubePair : Momentum →L[ℝ] Tube :=
  LinearMap.toContinuousLinearMap {
    toFun v := Complex.ofRealCLM.comp ((innerSL ℝ v).comp jointVector)
    map_add' := by
      intro x y
      apply ContinuousLinearMap.ext
      intro p
      change (⟪x+y,jointVector p⟫_ℝ : ℂ) =
        (⟪x,jointVector p⟫_ℝ : ℂ) + (⟪y,jointVector p⟫_ℝ : ℂ)
      rw [inner_add_left,Complex.ofReal_add]
    map_smul' := by
      intro r x
      apply ContinuousLinearMap.ext
      intro p
      change (⟪r • x,jointVector p⟫_ℝ : ℂ) = r • (⟪x,jointVector p⟫_ℝ : ℂ)
      rw [real_inner_smul_left,Complex.real_smul,Complex.ofReal_mul] }

theorem tube_pair_value (v : Momentum) (p : FourMomentum) :
    tubePair v p = (⟪v,jointVector p⟫_ℝ : ℂ) := rfl

def tubeTime (v : Momentum) := v 0 • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)

def tubeSpace (v : Momentum) := v - tubeTime v

def tubeRay (t : ℝ) := tubePosition.comp (ordered_coordinates t)

def tubePull (h : SL2) (t : ℝ) (v : Momentum) :=
  (-(Real.exp (-t) : ℂ)) • (tubePair (spinCoordinates h (tubeTime v)) +
    Complex.I • tubePair (spinCoordinates h (tubeSpace v)))

theorem tube_pair_time (v : Momentum) (p : FourMomentum) :
    tubePair (tubeTime v) p = ((v 0 * p.1 : ℝ) : ℂ) := by
  rw [tube_pair_value,tubeTime,real_inner_smul_left,EuclideanSpace.inner_single_left]
  simp
  exact Or.inl rfl

theorem tube_pair_space (v : Momentum) (p : FourMomentum) :
    tubePair (tubeSpace v) p = (⟪(splitPosition v).2,p.2⟫_ℝ : ℂ) := by
  rw [tubeSpace,map_sub,ContinuousLinearMap.sub_apply,tube_pair_time,tube_pair_value,jointVector_pair]
  change (↑(v 0 * p.1 + ⟪(splitPosition v).2,p.2⟫_ℝ) : ℂ) - ↑(v 0 * p.1) = _
  rw [Complex.ofReal_add,add_sub_cancel_left]

theorem tube_pull_one (t : ℝ) (v : Momentum) : tubePull 1 t v = tubeRay t v := by
  apply ContinuousLinearMap.ext
  intro p
  simp only [tubePull,spin_coordinates_one,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply,smul_eq_mul,tube_pair_time,tube_pair_space,tubeRay,
    ContinuousLinearMap.comp_apply,tube_value,ordered_components,real_inner_smul_left]
  push_cast
  ring

theorem tube_pull_match (mat : B₀.matrix g = (↑(h⁻¹) : Mat2)ᵀ.mulVecLin) (t : ℝ) (v : Momentum) :
    tubeMatch Z₀.action g (tubePull h t v) (tubeRay t v) := by
  intro p _
  rw [← tube_pull_one]
  simp only [tubePull,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    tube_pair_value,spin_coordinates_pair mat,spin_coordinates_one]

theorem tube_ray_inside (t : ℝ) {v : Momentum} (hv : 0 < v 0) : tubeInside (tubeRay t v) := by
  apply tube_position (u := ordered_coordinates t v)
  rw [ordered_components]
  exact mul_pos (Real.exp_pos _) hv

#print axioms XuGap.EnergyUnits.spin_coordinates_one
#print axioms XuGap.EnergyUnits.spin_coordinates_pair
#print axioms XuGap.EnergyUnits.tube_pair_value
#print axioms XuGap.EnergyUnits.tube_pair_time
#print axioms XuGap.EnergyUnits.tube_pair_space
#print axioms XuGap.EnergyUnits.tube_pull_one
#print axioms XuGap.EnergyUnits.tube_pull_match
#print axioms XuGap.EnergyUnits.tube_ray_inside

end EnergyUnits
end XuGap
