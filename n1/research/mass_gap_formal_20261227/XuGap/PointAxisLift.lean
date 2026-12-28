import XuGap.TransverseCircle

/-!
# The inverse boost in the laboratory frame and the two dotted eigenvalues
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

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {u : WeylPair} (hu : spinRay u 0 = 1)

variable (B) in
def SpinKinematics.labBoost (hu : spinRay u 0 = 1) (t : ℝ) : Λ :=
  (B.rotateTo hu)⁻¹ * (B.longitudinal t)⁻¹ * B.rotateTo hu

variable (B) in
theorem SpinKinematics.action_cancel (g : Λ) (x : WeylPair) :
    B.matrix g⁻¹ (B.matrix g x) = x := by
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]

variable (B) in
theorem SpinKinematics.lab_first (t : ℝ) :
    B.matrix (B.labBoost hu t) u = (Real.exp (t/2) : ℂ) • u := by
  have h : B.matrix (B.longitudinal t) (spinUnit 0) =
      (Real.exp (t/2) : ℂ)⁻¹ • spinUnit 0 := (B.diagonal t).choose_spec.1
  have k := B.action_cancel (B.longitudinal t) (spinUnit 0)
  rw [h,map_smul,inv_smul_eq_iff₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))] at k
  rw [labBoost,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,B.rotated_first hu,
    k,map_smul,← B.rotated_first hu,B.action_cancel]

variable (B) in
theorem SpinKinematics.lab_second (t : ℝ) :
    B.matrix (B.labBoost hu t) (spinPartner u) =
      (Real.exp (t/2) : ℂ)⁻¹ • spinPartner u := by
  have h : B.matrix (B.longitudinal t) (spinUnit 1) =
      (Real.exp (t/2) : ℂ) • spinUnit 1 := (B.diagonal t).choose_spec.2.1
  have k := B.action_cancel (B.longitudinal t) (spinUnit 1)
  rw [h,map_smul] at k
  have l := ((inv_smul_eq_iff₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (t/2)))).mpr k.symm).symm
  rw [labBoost,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,B.rotated_second hu,
    l,map_smul,← B.rotated_second hu,B.action_cancel]

variable (B) in
theorem SpinKinematics.lab_dotted (t : ℝ) :
    dottedMap (B.matrix (B.labBoost hu t)) (conj u) = (Real.exp (t/2) : ℂ) • conj u ∧
    dottedMap (B.matrix (B.labBoost hu t)) (spinPartner (conj u)) =
      (Real.exp (t/2) : ℂ)⁻¹ • spinPartner (conj u) := by
  simp only [spinPartner_conj,dottedMap,LinearMap.coe_mk,AddHom.coe_mk,starRingEnd_self_apply,
    B.lab_first hu,B.lab_second hu,conj_real_smul,← Complex.ofReal_inv,and_self]

variable (B) in
theorem SpinKinematics.lab_cancel (E : GapScale) :
    (B.adapted hu E).g * B.labBoost hu (Real.log (1/(E:ℝ))) = B.rotateTo hu := by
  rw [B.adapted_lift,labBoost]
  group

#print axioms XuGap.SpinKinematics.action_cancel
#print axioms XuGap.SpinKinematics.lab_first
#print axioms XuGap.SpinKinematics.lab_second
#print axioms XuGap.SpinKinematics.lab_dotted
#print axioms XuGap.SpinKinematics.lab_cancel

end XuGap
