import XuGap.UnitRapidity
import XuGap.TimeStabilizer

/-!
# One longitudinal boost in an adapted frame, followed on the right by a time stabilizer

Use the time-axis image in the original momentum action. The factorization
is in the actual group, including the kernel of the spin homomorphism.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {u : WeylPair} (r : RestAxes B u)

theorem RestAxes.north :
    r.isom (spinRay u) = euclidAxis 0 + euclidAxis 3 := by
  apply ext_inner_left ℝ
  intro v
  obtain ⟨k,rfl⟩ := r.isom.surjective v
  rw [r.isom.inner_map_map,← r.longitudinal,← spinRay_north,spinUnit_zero]

theorem RestAxes.boost_time_axis (t : ℝ) :
    Z.action.onMomenta (r.returnBoost t) (euclidAxis 0) =
      Real.cosh t • euclidAxis 0 + (-Real.sinh t) • (spinRay u - euclidAxis 0) := by
  apply r.isom.injective
  rw [r.return_momentum,forwardBoost_longPlane,map_add,map_smul,map_smul,map_sub,
    r.turn_time,r.north,add_sub_cancel_left]
  ext j
  fin_cases j <;> simp [longPlane,euclidAxis_read]

variable (B)
include B

theorem SpinKinematics.image_of_time (g : Λ) :
    ∃ (u : WeylPair) (r : RestAxes B u) (t : ℝ), Z.action.onMomenta g (euclidAxis 0) =
      Z.action.onMomenta (r.returnBoost t) (euclidAxis 0) := by
  let w := Z.action.onMomenta g (euclidAxis 0)
  obtain ⟨h,e⟩ := Z.action.axis_image g
  obtain ⟨t,ha,hb⟩ := unitRapidity h (norm_nonneg _) e
  obtain ⟨u,hu,k⟩ := unitDirection (splitPosition w).2
  refine ⟨u,B.rest hu,t,?_⟩
  rw [(B.rest hu).boost_time_axis,ha,hb,← k]
  exact momentum_space w

theorem SpinKinematics.factor_boost (g : Λ) :
    ∃ (u : WeylPair) (r : RestAxes B u) (t : ℝ) (a : Λ),
      (∀ v, Z.action.onMomenta a v 0 = v 0) ∧ g = r.returnBoost t * a := by
  obtain ⟨u,r,t,h⟩ := B.image_of_time g
  refine ⟨u,r,t,(r.returnBoost t)⁻¹ * g,B.stabilizer _ ?_,by group⟩
  rw [Z.action.onMomenta_mul,h,← Z.action.onMomenta_mul,inv_mul_cancel]
  change jointVector (Z.action.momentum 1 _) = _
  rw [Z.action.unitMomentum,joint_split]

#print axioms XuGap.RestAxes.north
#print axioms XuGap.RestAxes.boost_time_axis
#print axioms XuGap.SpinKinematics.image_of_time
#print axioms XuGap.SpinKinematics.factor_boost

end XuGap
