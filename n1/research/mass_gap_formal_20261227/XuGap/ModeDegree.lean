import XuGap.AngularMonomial

/-!
# A common finite angular degree for the test space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
namespace XuGap
attribute [local instance] sphere_compact

variable {n m : ℕ} {D : Submodule ℂ AngleTest}
variable {G : SphereFlows PlanePair} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : AngleModes ρ G E} (Y : ModePolynomial A)

def ModePolynomial.order := Finset.univ.sup Y.degree

omit [FiniteDimensional ℂ E] in
theorem ModePolynomial.degree_le (i : Fin Y.n) : Y.degree i ≤ Y.order :=
  Finset.le_sup (f := Y.degree) (Finset.mem_univ i)

omit [FiniteDimensional ℂ E] in
theorem ModePolynomial.test_eq (f : E) :
    A.val f = ∑ i, Y.coeff i f • angleMonomial (Y.row i) := by
  apply ContinuousMap.ext
  intro ω
  simp only [Y.restrict,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul,angleMonomial_apply]

omit [FiniteDimensional ℂ E] in
theorem ModePolynomial.read_test (h : ReadsDegree Y.order D) (f : E) : A.val f ∈ D := by
  rw [Y.test_eq]
  exact D.sum_mem fun i _ => D.smul_mem _ (h _ (Y.degree_le i) _)

omit [FiniteDimensional ℂ E] in
theorem ModePolynomial.read_coord (h : ReadsDegree (Y.order+1) D) (f : E) (j : Fin 4) :
    A.val f * angleCoord j ∈ D := by
  rw [Y.test_eq,Finset.sum_mul]
  apply D.sum_mem
  intro i _
  rw [smul_mul_assoc]
  exact D.smul_mem _ (h.next (Y.degree_le i) _ _)

#print axioms XuGap.ModePolynomial.degree_le
#print axioms XuGap.ModePolynomial.test_eq
#print axioms XuGap.ModePolynomial.read_test
#print axioms XuGap.ModePolynomial.read_coord

end XuGap
