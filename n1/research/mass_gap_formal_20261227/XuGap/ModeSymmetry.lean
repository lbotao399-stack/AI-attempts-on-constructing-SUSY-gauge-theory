import XuGap.AngleModes

/-!
# Infinitesimal rotations are skew and detect every nonconstant mode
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

theorem SphereLaw.swap (ρ : SphereLaw) (f g : AngleTest) :
    ρ.moment f g = ρ.moment g f := by
  simp only [moment,LinearMap.coe_mk,AddHom.coe_mk]
  simp_rw [mul_comm (f _)]

omit [FiniteDimensional ℂ E] in
theorem AngleModes.as_inner (a b : E) : ρ.moment (star (A.val a)) (A.val b) = ⟪a,b⟫_ℂ :=
  A.inner a b

omit [FiniteDimensional ℂ E] in
theorem AngleModes.skew (i : α) (a b : E) :
    ⟪A.D i a,b⟫_ℂ = -⟪a,A.D i b⟫_ℂ := by
  have hs : HasDerivAt (fun t => reangle (G.rot i t) (star (A.val a)))
      (star (A.val (A.D i a))) 0 :=
    (starL' ℝ : AngleTest ≃L[ℝ] AngleTest).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (A.slope_zero i a)
  have h := G.parts ρ i (ρ.weak_deriv _ (star (A.val a)) (A.slope_zero i b)) hs
  rwa [ρ.swap (A.val b),A.as_inner,A.as_inner] at h

omit [FiniteDimensional ℂ E] in
theorem AngleModes.invariant {a : E} (e : ∀ i, A.D i a = 0) (i : α) (t : ℝ)
    (ω : UnitSphere₃) : A.val a (sphereTurn (G.rot i t) ω) = A.val a ω := by
  have hz (t) : HasDerivAt (fun u => reangle (G.rot i u) (A.val a)) 0 t := by
    have h := A.slope i a t
    rw [e,map_zero] at h
    exact h
  have y := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
    (fun t => (hz t).deriv) t 0
  exact (congrArg (fun f : AngleTest => f ω) y).trans (congrArg (A.val a) (G.origin _ _))

omit [FiniteDimensional ℂ E] in
theorem AngleModes.detect {a : E} (e : ∀ i, A.D i a = 0) : a = 0 := by
  letI := ρ.prob
  have w := G.generates (A.val a) (A.invariant e)
  have m (ω) : A.val a ω = 0 := by
    have u := integral_congr_ae (μ := ρ.μ) (Eventually.of_forall (fun x => w x ω))
    rw [A.mean] at u
    simpa using u.symm
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← A.inner]
  simp [m]

#print axioms XuGap.SphereLaw.swap
#print axioms XuGap.AngleModes.as_inner
#print axioms XuGap.AngleModes.skew
#print axioms XuGap.AngleModes.invariant
#print axioms XuGap.AngleModes.detect

end XuGap
