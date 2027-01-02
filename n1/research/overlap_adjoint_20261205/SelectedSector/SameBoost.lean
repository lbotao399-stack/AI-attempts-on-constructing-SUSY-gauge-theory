import XuGap.NativeOriginalB7BoostCompatibility947
import XuGap.NativeOriginalB7PrimitiveCompatibility947
import XuGap.FiniteSpinOrbit

/-! The two boost constructions act identically on the physical
fields. The group elements may be distinct. This refines the matrix
comparison in NativeOriginalB7BoostCompatibility947. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {Z : ContinuumSector S L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace L] {B : SpinKinematics Z.action} {R : PointLorentz C B}
variable {u : WeylPair} (hu : spinRay u 0 = 1) (r : RestAxes B u)

theorem same_rotation : B.matrix r.rot⁻¹ = B.matrix (B.rotateTo hu)⁻¹ := by
  apply nativeOriginal_spinMap_ext
  intro i
  rw [r.reverse]
  fin_cases i
  · change spinAxes u 0 = B.matrix (B.rotateTo hu)⁻¹ (spinUnit 0)
    rw [show spinAxes u 0 = u by rfl,←B.rotated_first hu,B.action_cancel]
  · change spinAxes u 1 = B.matrix (B.rotateTo hu)⁻¹ (spinUnit 1)
    rw [nativeOriginal_spinAxes_partner,←B.rotated_second hu,B.action_cancel]

theorem same_forward (B : SpinKinematics Z.action) (t : ℝ) :
    B.matrix (B.forward t) = B.matrix (B.longitudinal t) := by
  rw [B.forward_symbol]
  apply nativeOriginal_spinMap_ext
  intro i
  fin_cases i
  · exact (longSpin_standard _).1.trans (B.diagonal t).choose_spec.1.symm
  · exact (longSpin_standard _).2.trans (B.diagonal t).choose_spec.2.1.symm

theorem inverse_equal {g h : L} (e : B.matrix g = B.matrix h) :
    B.matrix g⁻¹ = B.matrix h⁻¹ := by
  calc
    B.matrix g⁻¹ = B.matrix g⁻¹ * (B.matrix h * B.matrix h⁻¹) := by
      rw [←map_mul,mul_inv_cancel,map_one,mul_one]
    _ = B.matrix h⁻¹ := by rw [←mul_assoc,←e,←map_mul,inv_mul_cancel,map_one,one_mul]

theorem same_lab (t : ℝ) : B.matrix (B.labBoost hu t) =
    B.matrix (r.rot⁻¹ * (B.forward t)⁻¹ * r.rot) := by
  have k := inverse_equal (same_rotation hu r)
  rw [inv_inv,inv_inv] at k
  rw [SpinKinematics.labBoost,map_mul,map_mul,map_mul,map_mul,same_rotation hu r,
    inverse_equal (same_forward B t),k]

theorem same_action (Y : SpecialTensor R) (p₀ : ∀ i j, C.HasParity false (F.J i j))
    (p : (nativeOriginalOldSpinMultiplet Y p₀).tensorFields) (t : ℝ) :
    R.act (B.labBoost hu t) = r.localAct R t := by
  have h := (nativeOriginalOldSpinMultiplet Y p₀).factors p (same_lab hu r t)
  change R.act _ = R.act _ at h
  rw [h]
  ext v
  simp only [RestAxes.localAct,PointLorentz.pull,map_mul,Module.End.mul_apply,
    LinearMap.comp_apply]

#print axioms XuGap.SelectedSector.same_rotation
#print axioms XuGap.SelectedSector.same_forward
#print axioms XuGap.SelectedSector.inverse_equal
#print axioms XuGap.SelectedSector.same_lab
#print axioms XuGap.SelectedSector.same_action
end XuGap.SelectedSector
