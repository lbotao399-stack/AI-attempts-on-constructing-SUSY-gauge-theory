import TubeOrbit

/-! # Unitary spin rotations preserve both the Euclidean time and the physical energy cut -/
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

theorem tube_turn_split (r : SU2) (v : Momentum) :
    splitPosition (spinCoordinates r.val v) = Spectral.turn (Compose.rotate r).symm (splitPosition v) := by
  have e : Compose.merge (splitPosition v) = coordinates v := merge_split (coordinates v)
  have h := rotate_test r (splitPosition v)
  rw [e] at h
  exact h

theorem tube_turn_time (r : SU2) (v : Momentum) : spinCoordinates r.val v 0 = v 0 :=
  congrArg Prod.fst (tube_turn_split r v)

theorem tube_turn_axis (r : SU2) (v : Momentum) :
    spinCoordinates r.val (tubeTime v) = tubeTime v := by
  have h : splitPosition (tubeTime v) = (v 0,0) := by
    apply Prod.ext
    · change tubeTime v 0 = _
      simp [tube_time_entry]
    ext i
    change tubeTime v i.succ = 0
    simp [tube_time_entry]
  have e := tube_turn_split r (tubeTime v)
  rw [h,Spectral.turn,map_zero,← h] at e
  simpa only [jointVector_split] using congrArg jointVector e

theorem tube_turn_norm (r : SU2) (v : Momentum) : ‖spinCoordinates r.val v‖ = ‖v‖ := by
  have h (w : Momentum) :
      ‖w‖^2 = (splitPosition w).1 ^ 2 + ‖(splitPosition w).2‖^2 := by
    have p := jointVector_pair (splitPosition w) w
    rw [jointVector_split,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,← sq] at p
    exact p
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [h,h,tube_turn_split,Spectral.turn]
  simp

def tubeTurn (r : SU2) : Momentum ≃ₗᵢ[ℝ] Momentum where
  toLinearEquiv := (spinCoordinates r.val).toLinearEquiv
  norm_map' := tube_turn_norm r

theorem tube_turn_pull (r : SU2) (t : ℝ) (v : Momentum) :
    tubePull r.val t v = tubeRay t (tubeTurn r v) := by
  change _ = tubeRay t (spinCoordinates r.val v)
  have h : tubeTime (spinCoordinates r.val v) = tubeTime v := by
    rw [tubeTime,tube_turn_time]; rfl
  rw [← tube_pull_one]
  simp only [tubePull,tubeSpace,spin_coordinates_one,h,map_sub,tube_turn_axis]

theorem tube_turn_energy {r : SU2}
    (mat : B₀.matrix g = (↑(r.val⁻¹) : Mat2)ᵀ.mulVecLin) (p : FourMomentum) :
    (Z₀.action.momentum g p).1 = p.1 := by
  let v : Momentum := EuclideanSpace.single 0 1
  have h := spin_coordinates_pair mat (tubeTime v) p
  rw [tube_turn_axis,tubeTime,real_inner_smul_left,real_inner_smul_left,
    EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_left] at h
  simpa [v,EuclideanSpace.single_apply,jointVector] using h.symm

theorem tube_turn_cut (spin : spinMatch B₀ T) (r : SU2) (d : ℝ) (x : H) :
    J.cut d (T r.val x) = T r.val (J.cut d x) := by
  obtain ⟨g,hg,hT⟩ := spin r.val
  rw [hT,hT,JointSpectrum.cut,(Z₀.action.motion g).implement _ (energySymbol_bounded _)]
  have e : energySymbol d ∘ Z₀.action.momentum g = energySymbol d := by
    funext p
    simp [energySymbol,tube_turn_energy (r := r) hg]
  rw [e]

#print axioms XuGap.EnergyUnits.tube_turn_split
#print axioms XuGap.EnergyUnits.tube_turn_time
#print axioms XuGap.EnergyUnits.tube_turn_axis
#print axioms XuGap.EnergyUnits.tube_turn_norm
#print axioms XuGap.EnergyUnits.tube_turn_pull
#print axioms XuGap.EnergyUnits.tube_turn_energy
#print axioms XuGap.EnergyUnits.tube_turn_cut

end EnergyUnits
end XuGap
