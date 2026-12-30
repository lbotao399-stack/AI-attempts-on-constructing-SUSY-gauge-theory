import SelectedSector.Motion
import XuGap.ChargeFrame

/-! Dotted variations of all compact complex smears, from the two
real test parts. The crossed parity is the physical tag at that slot. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
variable (N : Laws J Z.fields)

/-- Linearity in the physical class at fixed parity extends to the
original complex test, without assuming complex-linearity of the test
on the real-smear catalogue. -/
def Laws.compact (f : SpaceTest) (p : Bool) :
    W →ₗ[ℂ] Module.End ℂ S.resolution.smooth :=
  N.tags.R (actualChartTest f).1 p + Complex.I • N.tags.R (actualChartTest f).2 p

theorem Laws.complex_read (f : SpaceTest) (hf : HasCompactSupport (⇑f : Momentum → ℂ))
    (p : Bool) (w : W) :
    N.compact f p w = (Z.fields.smear (p,w) f).act := by
  rw [Laws.compact,LinearMap.add_apply,LinearMap.smul_apply,N.tags.read,N.tags.read,
    (actualChartTest_eq f hf).1,(actualChartTest_eq f hf).2]
  exact actualPhysicalCompactSmear_split Z _ f hf

include N in
theorem Laws.dotted (j : Fin 2) (p : Bool) (w : W) (f : SpaceTest)
    (hf : HasCompactSupport (⇑f : Momentum → ℂ)) :
    gradedDiff (Z.fields.susy.bar j) (Z.fields.smear (p,w) f).act p =
      (Z.fields.smear (!p,bar j w) f).act := by
  have h := N.tags.K.barIdentity j (p,w) f hf
  rw [N.tags.parity,N.tags.hb] at h
  exact h

omit [CompleteSpace H] in
theorem graded_sum {D : Submodule ℂ H} (P : Fin 2 → Module.End ℂ D)
    (A : Module.End ℂ D) (p : Bool) (x : WeylPair) :
    gradedDiff (spinEval x P) A p =
      x 0 • gradedDiff (P 0) A p + x 1 • gradedDiff (P 1) A p := by
  cases p <;> simp [spinEval,gradedDiff,oddDiff,add_mul,mul_add,smul_mul_assoc,
    mul_smul_comm,smul_add,smul_sub] <;> abel

include N in
theorem Laws.column (x : WeylPair) (p : Bool) (w : W) (f : SpaceTest)
    (hf : HasCompactSupport (⇑f : Momentum → ℂ)) :
    gradedDiff (spinEval x Z.fields.susy.bar) (Z.fields.smear (p,w) f).act p =
      (Z.fields.smear (!p,spinEval x bar w) f).act := by
  rw [graded_sum,N.dotted _ _ _ _ hf,N.dotted _ _ _ _ hf,
    ←N.complex_read f hf,←N.complex_read f hf,←N.complex_read f hf]
  simp only [spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]

omit [CompleteSpace H] in
theorem graded_pass {D : Submodule ℂ H} {P A B : Module.End ℂ D}
    {p : Bool} (h : gradedDiff P A p = B) (x : D) :
    P (A x) = B x + actualRNFieldParityScalar p • A (P x) := by
  rw [←h]
  cases p <;> simp [gradedDiff,oddDiff,Module.End.mul_apply,actualRNFieldParityScalar]

#print axioms XuGap.SelectedSector.Laws.compact
#print axioms XuGap.SelectedSector.Laws.complex_read
#print axioms XuGap.SelectedSector.Laws.dotted
#print axioms XuGap.SelectedSector.graded_sum
#print axioms XuGap.SelectedSector.Laws.column
#print axioms XuGap.SelectedSector.graded_pass
end XuGap.SelectedSector
