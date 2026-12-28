import XuGap.SphereFlows

/-!
# A finite space of zero-mean spherical modes

Use the L² metric. The evaluation kernels are dual to the test
functions. Infinitesimal rotations preserve this finite space.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

attribute [local instance] sphere_compact

variable {α : Type}
variable {ρ : SphereLaw} {G : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

structure AngleModes (ρ : SphereLaw) (G : SphereFlows α) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  val : E →ₗ[ℂ] AngleTest
  eval : UnitSphere₃ → E
  cont : Continuous eval
  dual : ∀ f ω, ⟪eval ω,f⟫_ℂ = val f ω
  inner : ∀ f g, (∫ ω, conj (val f ω) * val g ω ∂ρ.μ) = ⟪f,g⟫_ℂ
  mean : ∀ f, (∫ ω, val f ω ∂ρ.μ) = 0
  D : α → Module.End ℂ E
  slope : ∀ i f t, HasDerivAt (fun u => reangle (G.rot i u) (val f))
    (reangle (G.rot i t) (val (D i f))) t

variable (A : AngleModes ρ G E)

omit [FiniteDimensional ℂ E] in
theorem AngleModes.slope_zero (i : α) (a : E) :
    HasDerivAt (fun u => reangle (G.rot i u) (A.val a)) (A.val (A.D i a)) 0 := by
  have e : reangle (G.rot i 0) (A.val (A.D i a)) = A.val (A.D i a) := by
    ext ω
    exact congrArg (A.val (A.D i a)) (G.origin _ _)
  exact e ▸ A.slope i a 0

omit [FiniteDimensional ℂ E] in
theorem AngleModes.eval_int : Integrable A.eval ρ.μ := ρ.integrable A.cont

theorem AngleModes.mean_zero : (∫ ω, A.eval ω ∂ρ.μ) = 0 := by
  letI := FiniteDimensional.complete ℂ E
  apply ext_inner_left ℂ
  intro f
  rw [← integral_inner A.eval_int,inner_zero_right]
  have h (ω) : ⟪f,A.eval ω⟫_ℂ = conj (A.val f ω) := by
    rw [← A.dual,inner_conj_symm]
  simp_rw [h]
  rw [integral_conj,A.mean,map_zero]

theorem AngleModes.reproduce (a : E) :
    (∫ ω, A.val a ω • A.eval ω ∂ρ.μ) = a := by
  letI := FiniteDimensional.complete ℂ E
  apply ext_inner_left ℂ
  intro b
  have h := ρ.integrable ((A.val a).continuous.smul A.cont)
  rw [← integral_inner h]
  have e (ω) : ⟪b,A.eval ω⟫_ℂ = conj (A.val b ω) := by
    rw [← A.dual,inner_conj_symm]
  simp_rw [inner_smul_right,e,mul_comm (A.val a _)]
  exact A.inner _ _

#print axioms XuGap.AngleModes.slope_zero
#print axioms XuGap.AngleModes.eval_int
#print axioms XuGap.AngleModes.mean_zero
#print axioms XuGap.AngleModes.reproduce

end XuGap
