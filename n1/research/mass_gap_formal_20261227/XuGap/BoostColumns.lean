import XuGap.AxisPlane
import XuGap.DottedColumns

/-!
# The determinant-one diagonal lift at the actual boost energy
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

theorem boostFactor_square (E : GapScale) :
    (boostFactor E (1/2))^2 = ((E:ℝ):ℂ)⁻¹ := by
  have h := E.2.1
  rw [pow_two,← boostFactor_add,show (1:ℝ)/2 + 1/2 = 1 by norm_num,
    boostFactor,mul_one,Real.exp_log (one_div_pos.mpr h),one_div,Complex.ofReal_inv]

theorem boostFactor_square_inv (E : GapScale) :
    ((boostFactor E (1/2))⁻¹)^2 = ((E:ℝ):ℂ) := by
  rw [inv_pow,boostFactor_square,inv_inv]

theorem momentumPair_columns {k q : Momentum}
    (a : ∀ i j, momentumPair k (spinUnit i) (spinUnit j) =
      momentumPair q (spinUnit i) (spinUnit j)) : k = q := by
  apply momentumPair_ext
  intro u z
  rw [← spinUnit_expansion u,← spinUnit_expansion z]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,a]

theorem spinUnit_real (i : Fin 2) : conj (spinUnit i) = spinUnit i := by
  ext k
  simp [spinUnit,Pi.single_apply]

variable [MeasurableSpace Λ] (B : SpinKinematics Z.action) (t : ℝ)

theorem SpinKinematics.diagonal :
    ∃ g, B.matrix g (spinUnit 0) = (Real.exp (t/2) : ℂ)⁻¹ • spinUnit 0 ∧
      B.matrix g (spinUnit 1) = (Real.exp (t/2) : ℂ) • spinUnit 1 ∧ (t = 0 → g = 1) := by
  by_cases ht : t = 0
  · exact ⟨1,by simp [ht],by simp [ht],fun _ => rfl⟩
  let c : ℂ := Real.exp (t/2)
  let M : Module.End ℂ WeylPair := spinColumn ![c⁻¹ • spinUnit 0,c • spinUnit 1]
  have e : M (spinUnit 0) = c⁻¹ • spinUnit 0 :=
    spinColumn_unit ![c⁻¹ • spinUnit 0,c • spinUnit 1] 0
  have k : M (spinUnit 1) = c • spinUnit 1 :=
    spinColumn_unit ![c⁻¹ • spinUnit 0,c • spinUnit 1] 1
  have d : unitSpin M := by
    rw [unitSpin,e,k]
    simp [spinUnit,Pi.single_apply,c,Real.exp_ne_zero]
  obtain ⟨g,h⟩ := B.full M d
  exact ⟨g,h ▸ e,h ▸ k,fun w => (ht w).elim⟩

#print axioms XuGap.boostFactor_square
#print axioms XuGap.boostFactor_square_inv
#print axioms XuGap.momentumPair_columns
#print axioms XuGap.spinUnit_real
#print axioms XuGap.SpinKinematics.diagonal

end XuGap
