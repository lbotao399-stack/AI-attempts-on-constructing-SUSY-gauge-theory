import XuGap.FixedPlane

/-!
# One rotation for the whole family and an identity lift at zero rapidity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] (B : SpinKinematics Z.action) {u : WeylPair}
    (hu : spinRay u 0 = 1)

def SpinKinematics.rotateTo (hu : spinRay u 0 = 1) : Λ := (B.to_pole hu).choose

def SpinKinematics.longitudinal (t : ℝ) : Λ := (B.diagonal t).choose

theorem SpinKinematics.longitudinal_zero : B.longitudinal 0 = 1 :=
  (B.diagonal 0).choose_spec.2.2 rfl

theorem SpinKinematics.rotated_first :
    B.matrix (B.rotateTo hu) u = spinUnit 0 := (B.to_pole hu).choose_spec.1

theorem SpinKinematics.rotated_second :
    B.matrix (B.rotateTo hu) (spinPartner u) = spinUnit 1 := (B.to_pole hu).choose_spec.2

theorem SpinKinematics.longitudinal_first (E : GapScale) :
    B.matrix (B.longitudinal (Real.log (1/(E:ℝ)))) (spinUnit 0) =
      (boostFactor E (1/2))⁻¹ • spinUnit 0 := by
  rw [boostFactor,← div_eq_mul_one_div]
  exact (B.diagonal _).choose_spec.1

theorem SpinKinematics.longitudinal_second (E : GapScale) :
    B.matrix (B.longitudinal (Real.log (1/(E:ℝ)))) (spinUnit 1) =
      boostFactor E (1/2) • spinUnit 1 := by
  rw [boostFactor,← div_eq_mul_one_div]
  exact (B.diagonal _).choose_spec.2.1

def SpinKinematics.adapted (hu : spinRay u 0 = 1) (E : GapScale) : AdaptedBoost Z.action E :=
  SpinKinematics.adapt hu (B.rotated_first hu) (B.rotated_second hu)
    (B.longitudinal_first E) (B.longitudinal_second E)

theorem SpinKinematics.adapted_lift (E : GapScale) :
    (B.adapted hu E).g = B.longitudinal (Real.log (1/(E:ℝ))) * B.rotateTo hu := rfl

theorem SpinKinematics.at_unit : (B.adapted hu physicalUnit).g = B.rotateTo hu := by
  rw [B.adapted_lift]
  simp [physicalUnit,B.longitudinal_zero]

theorem SpinKinematics.adapted_pair (E : GapScale) :
    B.matrix (B.adapted hu E).g u = (boostFactor E (1/2))⁻¹ • spinUnit 0 ∧
    B.matrix (B.adapted hu E).g (spinPartner u) = boostFactor E (1/2) • spinUnit 1 := by
  simp only [B.adapted_lift,map_mul,Module.End.mul_apply,B.rotated_first hu,B.rotated_second hu]
  exact ⟨B.longitudinal_first E,B.longitudinal_second E⟩

#print axioms XuGap.SpinKinematics.longitudinal_zero
#print axioms XuGap.SpinKinematics.rotated_first
#print axioms XuGap.SpinKinematics.rotated_second
#print axioms XuGap.SpinKinematics.longitudinal_first
#print axioms XuGap.SpinKinematics.longitudinal_second
#print axioms XuGap.SpinKinematics.adapted_lift
#print axioms XuGap.SpinKinematics.at_unit
#print axioms XuGap.SpinKinematics.adapted_pair

end XuGap
