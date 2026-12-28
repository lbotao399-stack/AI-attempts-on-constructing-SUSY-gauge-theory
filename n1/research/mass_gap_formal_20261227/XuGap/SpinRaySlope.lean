import XuGap.SpinLift
import XuGap.CurrentFrame
import XuGap.BoostColumns

/-!
# The common Cartan factor of the axial field and null translation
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
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}

def rayFactor (z : ℂ) : ℂ := Complex.exp (z/2) * conj (Complex.exp (z/2))

theorem rayFactor_zero : rayFactor 0 = 1 := by simp [rayFactor]

theorem rayFactor_slope : LeftSlope rayFactor (1/2) := by
  have h : HasDerivAt (fun z : ℂ => Complex.exp (z/2)) (1/2) 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).div_const 2).cexp
  simpa [rayFactor] using (LeftSlope.of_deriv h).mul (LeftSlope.of_conjugate h)

theorem cartan_first (z : ℂ) :
    cartanPath.mat z (spinUnit 0) = Complex.exp (z/2) • spinUnit 0 := by
  simpa [cartanPath,neg_div,Complex.exp_neg] using (longSpin_standard (Complex.exp (-z/2))).1

theorem cartan_second (z : ℂ) :
    dottedMap (cartanPath.mat z) (conj (spinUnit 0)) =
      conj (Complex.exp (z/2)) • conj (spinUnit 0) := by
  rw [dottedMap_conj,cartan_first]
  ext i
  simp

variable (R)

theorem PointLorentz.track_current (z : ℂ) :
    R.act (B.track cartanPath z) (F.J 0 0) = rayFactor z • F.J 0 0 := by
  have b : F.axialState (spinUnit 0,conj (spinUnit 0)) = F.J 0 0 := by
    rw [spinUnit_real,PointMultiplet.axialState,PointMultiplet.axialForm,
      spinColumn_unit,spinColumn_unit]
    rfl
  rw [← b,R.axial,B.track_read,cartan_first,cartan_second,F.axial_homogeneous]
  rfl

theorem PointLorentz.track_derivative (z : ℂ) (v : V) :
    R.act (B.track cartanPath z) (F.nullD (spinUnit 0) v) =
      rayFactor z • F.nullD (spinUnit 0) (R.act (B.track cartanPath z) v) := by
  rw [F.null_translation,R.translate,F.null_translation,B.track_read,
    cartan_first,cartan_second]
  simp only [rayFactor,map_smul,LinearMap.smul_apply,smul_smul,mul_comm (conj _ : ℂ)]

#print axioms XuGap.rayFactor_zero
#print axioms XuGap.rayFactor_slope
#print axioms XuGap.cartan_first
#print axioms XuGap.cartan_second
#print axioms XuGap.PointLorentz.track_current
#print axioms XuGap.PointLorentz.track_derivative

end XuGap
