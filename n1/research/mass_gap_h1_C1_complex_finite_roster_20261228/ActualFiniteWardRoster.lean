import XuGap.ActualLocalQuadraticWard
import XuGap.SpinCharge
noncomputable section
open Set
open scoped ComplexConjugate
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
variable (A:Module.End ℂ S.resolution.smooth)
omit [CompleteSpace H] in
theorem actualGradedDiff_add (Q P:Module.End ℂ S.resolution.smooth) (s:Bool):
    gradedDiff (Q+P) A s=gradedDiff Q A s+gradedDiff P A s:=by
  cases s <;> simp only [gradedDiff,oddDiff,Bool.false_eq_true,if_false,if_true] <;> noncomm_ring
omit [CompleteSpace H] in
theorem actualGradedDiff_smul (Q:Module.End ℂ S.resolution.smooth) (c:ℂ) (s:Bool):
    gradedDiff (c • Q) A s=c • gradedDiff Q A s:=by
  cases s <;> simp [gradedDiff,oddDiff,mul_smul_comm,smul_mul_assoc,smul_add,smul_sub]

theorem actualLocalSpin_square_rows (O:Set Momentum) (p:Bool)
    (hQ:∀ i:Fin 2,gradedDiff (X.fields.susy.Q i) A p∈actualLocalLinearRow X.fields O (!p))
    (hbar:∀ i:Fin 2,gradedDiff (X.fields.susy.bar i) A p∈actualLocalLinearRow X.fields O (!p))
    (hP:∀ i:Fin 4,gradedDiff (X.fields.susy.P i) A false∈actualLocalLinearRow X.fields O p) (z:ℂ):
    gradedDiff (X.fields.susy.spin z) A p∈actualLocalLinearRow X.fields O (!p)∧
      gradedDiff (X.fields.susy.spin z*X.fields.susy.spin z) A false∈actualLocalLinearRow X.fields O p:=by
  constructor
  · unfold Superalgebra.spin Superalgebra.spinQ Superalgebra.spinBar
    simp_rw [actualGradedDiff_add,actualGradedDiff_smul]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hQ 0) (Submodule.smul_mem _ _ (hQ 1)))
      (Submodule.add_mem _ (hbar 0) (Submodule.smul_mem _ _ (hbar 1)))
  · have hb (i j:Fin 2):gradedDiff (bispinor X.fields.susy.P i j) A false∈actualLocalLinearRow X.fields O p:=by
      fin_cases i <;> fin_cases j
      · change gradedDiff (X.fields.susy.P 0+X.fields.susy.P 3) A false∈_
        rw [actualGradedDiff_add]
        exact Submodule.add_mem _ (hP 0) (hP 3)
      · change gradedDiff (X.fields.susy.P 1-Complex.I • X.fields.susy.P 2) A false∈_
        have he:gradedDiff (X.fields.susy.P 1-Complex.I • X.fields.susy.P 2) A false=
          gradedDiff (X.fields.susy.P 1) A false-Complex.I • gradedDiff (X.fields.susy.P 2) A false:=by
          unfold gradedDiff oddDiff
          simp only [Bool.false_eq_true,if_false,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,smul_sub]
          abel
        rw [he]
        exact Submodule.sub_mem _ (hP 1) (Submodule.smul_mem _ _ (hP 2))
      · change gradedDiff (X.fields.susy.P 1+Complex.I • X.fields.susy.P 2) A false∈_
        rw [actualGradedDiff_add,actualGradedDiff_smul]
        exact Submodule.add_mem _ (hP 1) (Submodule.smul_mem _ _ (hP 2))
      · change gradedDiff (X.fields.susy.P 0-X.fields.susy.P 3) A false∈_
        have he:gradedDiff (X.fields.susy.P 0-X.fields.susy.P 3) A false=
          gradedDiff (X.fields.susy.P 0) A false-gradedDiff (X.fields.susy.P 3) A false:=by
          unfold gradedDiff oddDiff
          simp only [Bool.false_eq_true,if_false,mul_sub,sub_mul]
          abel
        rw [he]
        exact Submodule.sub_mem _ (hP 0) (hP 3)
    rw [Superalgebra.spin_square]
    unfold Superalgebra.spinP
    rw [actualGradedDiff_smul,actualGradedDiff_add,actualGradedDiff_add,actualGradedDiff_add,
      actualGradedDiff_smul,actualGradedDiff_smul,actualGradedDiff_smul]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (hb 0 0) (Submodule.smul_mem _ _ (hb 0 1)))
      (Submodule.smul_mem _ _ (hb 1 0))) (Submodule.smul_mem _ _ (hb 1 1)))

theorem actualLocalVariational_spinSquare (O:Set Momentum)
    (hA:A∈actualLocalLinearRow X.fields O true)
    (hQ:∀ i:Fin 2,gradedDiff (X.fields.susy.Q i) A true∈actualLocalLinearRow X.fields O false)
    (hbar:∀ i:Fin 2,gradedDiff (X.fields.susy.bar i) A true∈actualLocalLinearRow X.fields O false)
    (hP:∀ i:Fin 4,gradedDiff (X.fields.susy.P i) A false∈actualLocalLinearRow X.fields O true) (z:ℂ):
    A∈actualLocalVariationalOdd X (X.fields.susy.spin z) true O∧
      A∈actualLocalVariationalOdd X (X.fields.susy.spin z*X.fields.susy.spin z) false O:=by
  obtain ⟨h1,h2⟩:=actualLocalSpin_square_rows X A O true hQ hbar hP z
  exact ⟨⟨hA,h1⟩,⟨hA,h2⟩⟩

#print axioms XuGap.actualGradedDiff_add
#print axioms XuGap.actualGradedDiff_smul
#print axioms XuGap.actualLocalSpin_square_rows
#print axioms XuGap.actualLocalVariational_spinSquare
end XuGap
