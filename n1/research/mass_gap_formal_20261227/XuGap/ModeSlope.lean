import XuGap.PolynomialTurn

/-!
# Ordinary directional derivatives of polynomial tests compute the generators
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

attribute [local instance] sphere_compact

variable {α : Type}
variable {ρ : SphereLaw} {G : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (A : AngleModes ρ G E)
variable {A} (Y : ModePolynomial A)

def ModePolynomial.extension (f : E) (w : Momentum) := Y.value (fun j => w j) f

omit [FiniteDimensional ℂ E] in
theorem ModePolynomial.extension_diff (f : E) : Differentiable ℝ (Y.extension f) := by
  unfold extension
  simp_rw [Y.value_apply]
  refine Differentiable.sum fun i _ => Differentiable.const_mul ?_ _
  generalize (Finset.univ : Finset (Fin (Y.degree i))) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s h ih =>
    simp_rw [Finset.prod_insert h]
    exact (Complex.ofRealCLM.differentiable.comp
      (EuclideanSpace.proj (Y.row i j) : Momentum →L[ℝ] ℝ).differentiable).mul ih

omit [FiniteDimensional ℂ E] in
theorem ModePolynomial.extension_sphere (f : E) (ω : UnitSphere₃) :
    Y.extension f ω.val = A.val f ω := Y.on_sphere ω f

variable (A) in
omit [FiniteDimensional ℂ E] in
theorem AngleModes.point_slope (i : α) (f : E) (ω : UnitSphere₃) :
    HasDerivAt (fun t => A.val f (sphereTurn (G.rot i t) ω)) (A.val (A.D i f) ω) 0 := by
  exact (ContinuousMap.evalCLM ℝ (M := ℂ) ω).hasFDerivAt.comp_hasDerivAt 0
    (A.slope_zero i f)

omit [FiniteDimensional ℂ E] in
theorem ModePolynomial.derivative (i : α) (f : E) (ω : UnitSphere₃) :
    fderiv ℝ (Y.extension f) ω.val (G.speed i ω.val) = A.val (A.D i f) ω := by
  have a := ((Y.extension_diff f) (G.rot i 0 ω.val)).hasFDerivAt.comp_hasDerivAt 0
    (G.deriv i ω.val)
  rw [G.start] at a
  have e : Y.extension f ∘ (fun t => G.rot i t ω.val) =
      fun t => A.val f (sphereTurn (G.rot i t) ω) :=
    funext fun t => Y.extension_sphere f (sphereTurn _ ω)
  rw [e] at a
  exact a.unique (A.point_slope i f ω)

#print axioms XuGap.ModePolynomial.extension_diff
#print axioms XuGap.ModePolynomial.extension_sphere
#print axioms XuGap.AngleModes.point_slope
#print axioms XuGap.ModePolynomial.derivative

end XuGap
