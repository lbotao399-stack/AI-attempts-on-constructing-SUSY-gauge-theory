import XuGap.AngleMatch

/-!
# The constant mode and the tested directional modes

Separate the scale of the displacement from its angular test.
The time coordinate already contains the continuation factor.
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
variable [Fintype α]

def AngleModes.shape (h : AngleTest) : ℂ × E :=
  (∫ ω, h ω ∂ρ.μ,∫ ω, h ω • A.eval ω ∂ρ.μ)

omit [Fintype α] in
theorem AngleModes.constant : A.shape 1 = (1,0) := by
  letI := ρ.prob
  simp [shape,A.mean_zero]

omit [Fintype α] in
theorem AngleModes.direction (f : E) : A.shape (A.val f) = (0,f) :=
  Prod.ext (A.mean f) (A.reproduce f)

def AngleModes.shift (f : E) (j : Fin 4) :=
  ∑ i, A.shape (G.probe (A.dualTest f i) i j 0)

def radiusC (t : ℝ) : ℂ := Real.exp (-t)

theorem radiusC_tendsto : Tendsto radiusC atTop (𝓝 0) := by
  simpa only [Complex.ofReal_zero] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.ofReal)

theorem wickHalf_radial (t : ℝ) (j : Fin 4) : wickHalf t j = radiusC t * wickHalf 0 j := by
  simp [wickHalf,radiusC]
  ring_nf

omit [Fintype α] in
theorem SphereFlows.test_radial (h : AngleTest) (i : α) (j : Fin 4) (t : ℝ)
    (a : AngleTest) : ρ.moment (G.probe h i j t) a =
      radiusC t * ρ.moment (G.probe h i j 0) a := by
  have e : G.probe h i j t = radiusC t • G.probe h i j 0 := by
    rw [probe,probe,wickHalf_radial,smul_smul]
  rw [e,ρ.swap,map_smul,← ρ.swap,smul_eq_mul]

#print axioms XuGap.AngleModes.constant
#print axioms XuGap.AngleModes.direction
#print axioms XuGap.radiusC_tendsto
#print axioms XuGap.wickHalf_radial
#print axioms XuGap.SphereFlows.test_radial

end XuGap
