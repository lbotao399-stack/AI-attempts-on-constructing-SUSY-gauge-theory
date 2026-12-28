import XuGap.ModeDegree

/-!
# One additional Cartesian factor suffices for every angular one-form test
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

theorem SphereFlows.coordinate.component (axes : G.coordinate) (i : PlanePair) (j : Fin 4) :
    G.component i j = (euclidAxis i.1 j:ℂ) • angleCoord i.2 -
      (euclidAxis i.2 j:ℂ) • angleCoord i.1 := by
  apply ContinuousMap.ext
  intro ω
  change (G.speed i ω.val j:ℂ) = (euclidAxis i.1 j:ℂ) * ω.val i.2 -
    (euclidAxis i.2 j:ℂ) * ω.val i.1
  rw [axes i ω.val]
  simp [mul_comm]

omit [FiniteDimensional ℂ E] in
theorem ModePolynomial.read_velocity (axes : G.coordinate) (h : ReadsDegree (Y.order+1) D)
    (f : E) (i : PlanePair) (j : Fin 4) : G.probe (A.val f) i j 0 ∈ D := by
  rw [SphereFlows.probe,axes.component,mul_sub,mul_smul_comm,mul_smul_comm]
  exact D.smul_mem _ (D.sub_mem (D.smul_mem _ (Y.read_coord h _ _))
    (D.smul_mem _ (Y.read_coord h _ _)))

theorem ModePolynomial.read_dual (axes : G.coordinate) (h : ReadsDegree (Y.order+1) D)
    (f : E) (i : PlanePair) (j : Fin 4) : G.probe (A.dualTest f i) i j 0 ∈ D :=
  Y.read_velocity axes h _ _ _

#print axioms XuGap.SphereFlows.coordinate.component
#print axioms XuGap.ModePolynomial.read_velocity
#print axioms XuGap.ModePolynomial.read_dual

end XuGap
