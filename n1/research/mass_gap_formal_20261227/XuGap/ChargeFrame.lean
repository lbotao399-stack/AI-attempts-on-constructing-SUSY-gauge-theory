import XuGap.AxisLift

/-!
# A common spin frame constructed from the two physical left charges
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

theorem ContinuumSector.coreQ_scale (Z : ContinuumSector J Λ ι) (c : ℂ) (u : WeylPair) :
    Z.coreQ (c • u) = c • Z.coreQ u := by
  simp only [coreQ,spinEval,Pi.smul_apply,smul_eq_mul,smul_add,smul_smul]

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u : WeylPair}

def SpinKinematics.chargeLaw (B : SpinKinematics Z.action) : Prop :=
  ∀ g j (i : J.resolution.smooth), Z.coreQ (B.matrix g (spinUnit j)) (Z.action.transform g i) =
    Z.action.transform g (Z.fields.susy.Q j i)

variable (h : B.chargeLaw) (hu : spinRay u 0 = 1)

include h in
theorem SpinKinematics.spin_covariant (g : Λ) (x : WeylPair) (i : J.resolution.smooth) :
    Z.coreQ (B.matrix g x) (Z.action.transform g i) = Z.action.transform g (Z.coreQ x i) := by
  conv_lhs => rw [← spinUnit_expansion x]
  have a (v w : WeylPair) : Z.coreQ (v+w) = Z.coreQ v + Z.coreQ w := by
    simp only [ContinuumSector.coreQ,spinEval,Pi.add_apply,add_smul]
    abel
  rw [map_add,a,map_smul,map_smul,Z.coreQ_scale,Z.coreQ_scale,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,h,h]
  simp only [ContinuumSector.coreQ,spinEval,LinearMap.add_apply,LinearMap.smul_apply]
  apply Subtype.ext
  simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,LorentzAction.transform,map_add,map_smul]

include h hu in
theorem SpinKinematics.turn (E : GapScale) :
    SpinTurn Z (B.adapted hu E).g E u (spinUnit 0) := by
  intro i
  rw [← SpinKinematics.spin_covariant h,(B.adapted_pair hu E).1,Z.coreQ_scale,
    LinearMap.smul_apply,smul_inv_smul₀ (boostFactor_ne _ _)]

def SpinKinematics.frame (h : B.chargeLaw) (hu : spinRay u 0 = 1) :
    SpinFrame Z u (spinUnit 0) where
  lab := hu
  axes := spinUnit_time 0
  boost := B.adapted hu
  spin := SpinKinematics.turn h hu

theorem SpinKinematics.alignment : (SpinKinematics.frame h hu).aligned B := by
  intro E
  rw [spinPartner_unit_zero]
  exact B.adapted_pair hu E

include h in
theorem SpinKinematics.all_frames : B.frames := by
  intro x hx
  exact ⟨spinUnit 0,SpinKinematics.frame h hx,fun E => (B.adapted_pair hx E).1⟩

theorem SpinKinematics.fixed_offset {x : Spatial} (p : ⟪spaceVector x,spinRay u⟫_ℝ = 0) :
    (SpinKinematics.frame h hu).separation x
      (spatialPart (Z.action.position (B.rotateTo hu) (spaceVector x))) := by
  intro E
  exact SpinKinematics.boost_separation (B.longitudinal_first E) (B.longitudinal_second E)
    hu (B.rotated_first hu) (B.rotated_second hu) p

#print axioms XuGap.ContinuumSector.coreQ_scale
#print axioms XuGap.SpinKinematics.spin_covariant
#print axioms XuGap.SpinKinematics.turn
#print axioms XuGap.SpinKinematics.alignment
#print axioms XuGap.SpinKinematics.all_frames
#print axioms XuGap.SpinKinematics.fixed_offset

end XuGap
