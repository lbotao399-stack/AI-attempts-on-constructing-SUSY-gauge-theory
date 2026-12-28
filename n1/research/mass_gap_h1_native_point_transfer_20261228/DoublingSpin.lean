import D4Bridge.SpinPivot

/-! One torus element doubles the parameter of every upper shear. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}

theorem upper_identity : upperSpin 0 = 1 := by
  apply columns_ext
  intro i
  fin_cases i
  · exact upper_first _
  · change upperSpin _ (spinUnit 1) = spinUnit 1
    rw [upper_second,zero_smul,zero_add]

theorem upper_product (z w : ℂ) : upperSpin (z+w) = upperSpin z * upperSpin w := by
  apply columns_ext
  intro i
  fin_cases i <;> simp only [Module.End.mul_apply,Fin.zero_eta,Fin.mk_one,upper_first,
    upper_second,map_smul,map_add,add_smul]
  module

theorem doubling_spin (B : SpinKinematics Z.action) :
    ∃ s : Λ, ∀ z : ℂ, B.matrix (s*upperLift B z*s⁻¹) = upperSpin (z+z) := by
  let a : ℂ := Real.sqrt 2
  have ha : a^2 = 2 := by
    simp [a,← Complex.ofReal_pow,Real.sq_sqrt]
  have h : a ≠ 0 := by intro e; norm_num [e] at ha
  have k (z : ℂ) : a⁻¹ * (z+z) = z*a := by
    field_simp
    linear_combination -z*ha
  refine ⟨rootDiagonal B a,fun z => ?_⟩
  have eq : B.matrix (rootDiagonal B a * upperLift B z) =
      upperSpin (z+z) * B.matrix (rootDiagonal B a) := by
    rw [map_mul,root_matrix B h,upper_matrix]
    apply columns_ext
    intro i
    fin_cases i <;> simp only [Module.End.mul_apply,Fin.zero_eta,Fin.mk_one,
      torus_first,torus_second,upper_first,upper_second,map_smul,map_add,smul_add,smul_smul,k]
  rw [map_mul,eq,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

#print axioms XuGap.NativeSchwartz.upper_identity
#print axioms XuGap.NativeSchwartz.upper_product
#print axioms XuGap.NativeSchwartz.doubling_spin
end XuGap.NativeSchwartz
