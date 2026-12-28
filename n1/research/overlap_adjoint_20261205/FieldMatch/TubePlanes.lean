import TubePauli

/-! # All six Euclidean planes with the phase from the reflected spatial coordinates -/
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

def tubePlane (i j : Fin 4) :=
  cone_generator (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem tube_plane_entry (i j : Fin 4) (v : Momentum) (l : Fin 4) :
    tubePlane i j v l = v i * (if l = j then 1 else 0) - v j * (if l = i then 1 else 0) := by
  simp [tubePlane,cone_generator,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]

theorem tube_time_entry (v : Momentum) (i : Fin 4) :
    tubeTime v i = v 0 * (if i = 0 then 1 else 0) := by
  simp [tubeTime,EuclideanSpace.single_apply]

theorem tube_space_entry (v : Momentum) (i : Fin 4) :
    tubeSpace v i = v i - tubeTime v i := rfl

theorem tube_six (i j : Fin 4) (h : i < j) :
    ∃ a b c k : ℂ, k ≠ 0 ∧ ∀ t v,
      tubeVelocity (spinSlope a b c) t v = k • tubeRay t (tubePlane i j v) := by
  fin_cases i <;> fin_cases j <;> try contradiction
  refine ⟨0,1,1,-2*Complex.I,by simp,?_⟩
  rotate_left
  refine ⟨0,-Complex.I,Complex.I,-2*Complex.I,by simp,?_⟩
  rotate_left
  refine ⟨1,0,0,-2*Complex.I,by simp,?_⟩
  rotate_left
  refine ⟨Complex.I,0,0,2,by norm_num,?_⟩
  rotate_left
  refine ⟨0,-1,1,2,by norm_num,?_⟩
  rotate_left
  refine ⟨0,Complex.I,Complex.I,2,by norm_num,?_⟩
  rotate_left
  all_goals
    intro t v
    apply ContinuousLinearMap.ext
    intro p
    rw [← tube_pull_one]
    simp only [tubePull,tubeVelocity,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply,smul_eq_mul,tube_pair_spin,spin_coordinates_one]
    simp [tube_pair_sum,tube_space_entry,tube_time_entry,tube_plane_entry]
    ring_nf
    all_goals simp [Complex.I_sq]

#print axioms XuGap.EnergyUnits.tube_plane_entry
#print axioms XuGap.EnergyUnits.tube_time_entry
#print axioms XuGap.EnergyUnits.tube_space_entry
#print axioms XuGap.EnergyUnits.tube_six

end EnergyUnits
end XuGap
