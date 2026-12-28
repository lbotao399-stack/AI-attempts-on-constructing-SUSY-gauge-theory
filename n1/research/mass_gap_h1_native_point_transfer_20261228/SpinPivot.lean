import D4Bridge.RootCharts

/-! An explicit factorization using the first entry of the spin matrix. The diagonal is also a product of root elements and one fixed turn. -/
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
variable (B : SpinKinematics Z.action)

def rootDiagonal (a : ℂ) : Λ :=
  upperLift B a * lowerLift B (-a⁻¹) * upperLift B a * weylLift B

theorem root_matrix {a : ℂ} (ha : a ≠ 0) :
    B.matrix (rootDiagonal B a) = torusSpin a := by
  apply columns_ext
  intro i
  fin_cases i
  · change B.matrix _ (spinUnit 0) = torusSpin a (spinUnit 0)
    rw [rootDiagonal,map_mul,map_mul,map_mul,Module.End.mul_apply,weyl_left,
      Module.End.mul_apply,upper_matrix,upper_second,Module.End.mul_apply,map_add,map_smul,
      lower_left,lower_right,torus_first]
    simp [smul_add,smul_smul,ha,upper_first]
  · change B.matrix _ (spinUnit 1) = torusSpin a (spinUnit 1)
    rw [rootDiagonal,map_mul,map_mul,map_mul,Module.End.mul_apply,weyl_right,
      Module.End.mul_apply,upper_matrix,map_neg,upper_first,Module.End.mul_apply,map_neg,
      lower_left,map_neg,map_add,map_smul,upper_first,upper_second,torus_second]
    simp [smul_add,smul_smul,ha]

def pivotProduct (a b c : ℂ) : Λ :=
  lowerLift B (c/a) * rootDiagonal B a * upperLift B (b/a)

theorem pivot_matrix (g : Λ) {a b c : ℂ}
    (e : B.matrix g (spinUnit 0) 0 = a) (f : B.matrix g (spinUnit 1) 0 = b)
    (j : B.matrix g (spinUnit 0) 1 = c) (ha : a ≠ 0) :
    B.matrix (pivotProduct B a b c) = B.matrix g := by
  have r := B.proper g
  rw [unitSpin,e,f,j] at r
  apply columns_ext
  intro i
  rw [pivotProduct,map_mul,map_mul,upper_matrix,root_matrix B ha]
  fin_cases i
  · change (_ : Module.End ℂ WeylPair) (spinUnit 0) = B.matrix g (spinUnit 0)
    rw [Module.End.mul_apply,upper_first,Module.End.mul_apply,torus_first,map_smul,lower_left]
    ext l
    fin_cases l <;> simp only [Fin.zero_eta,Fin.mk_one,e,j,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      <;> simp [spinUnit,Pi.single_apply,ha]
    field_simp
  · change (_ : Module.End ℂ WeylPair) (spinUnit 1) = B.matrix g (spinUnit 1)
    rw [Module.End.mul_apply,upper_second,Module.End.mul_apply,map_add,map_smul,
      torus_first,torus_second,map_add,map_smul,map_smul,map_smul,lower_left,lower_right]
    ext l
    fin_cases l
    · change _ = B.matrix g (spinUnit 1) 0
      rw [f]
      simp [spinUnit,Pi.single_apply,ha]
    · change _ = B.matrix g (spinUnit 1) 1
      simp only [Fin.mk_one,Pi.smul_apply,Pi.add_apply,smul_eq_mul,show spinUnit 0 1 = 0 by
        simp [spinUnit,Pi.single_apply],show spinUnit 1 1 = 1 by simp [spinUnit]]
      field_simp
      linear_combination -r

#print axioms XuGap.NativeSchwartz.rootDiagonal
#print axioms XuGap.NativeSchwartz.root_matrix
#print axioms XuGap.NativeSchwartz.pivotProduct
#print axioms XuGap.NativeSchwartz.pivot_matrix
end XuGap.NativeSchwartz
