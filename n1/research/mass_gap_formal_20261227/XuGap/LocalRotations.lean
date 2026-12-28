import XuGap.RotationPatch
import XuGap.MomentumContinuity
import XuGap.CompactLifts

/-!
# Small lifts of spatial rotations in a spin realization

Localize the proper rotations in a single translate, and then translate
the resulting momentum actions back by the lift of the central rotation.
The action need not be faithful.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}

variable [MeasurableSpace Λ] [BorelSpace Λ] [IsTopologicalGroup Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    {A : LorentzAction J Λ} (B : SpinKinematics A)

include B in
theorem SpinKinematics.cap_near_one (U : Set Λ) (hu : U ∈ 𝓝 1) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∃ g ∈ U, A.momentum g = spatialTurn (capTurn z.1 z.2).symm := by
  letI : CompleteSpace SpaceRotation := properRotations_closed.completeSpace_coe
  letI : Nonempty SpaceRotation := ⟨toSpaceRotation (capTurn 0 0) (capTurn_proper 0 0)⟩
  obtain ⟨R,g,hg,h⟩ := compact_lift_patch B.momentum_cont SpaceRotation.turn_cont
    (fun S => A.rotation S.iso S.iso_det) hu
  have t : Tendsto R.around (𝓝 0) (𝓝 R) := by
    simpa only [R.around_zero] using (R.around_cont.tendsto 0)
  filter_upwards [t.eventually h] with z hz
  obtain ⟨a,ha,hU⟩ := hz
  refine ⟨g⁻¹*a,hU,?_⟩
  funext p
  let q := spatialTurn (capTurn z.1 z.2).symm p
  have eq : A.momentum a p = A.momentum g q := by rw [ha,hg]; rfl
  rw [A.productMomentum,eq,← A.productMomentum, inv_mul_cancel,A.unitMomentum]

#print axioms XuGap.SpinKinematics.cap_near_one

end XuGap
