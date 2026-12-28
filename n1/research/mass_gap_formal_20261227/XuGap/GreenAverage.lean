import XuGap.ModeLaplacian

/-!
# Reading the directional correction by testing the derivatives

Index exact one-form tests by the scalar mode after applying the
Poisson inverse. In these coordinates the divergence map is identity.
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

def AngleModes.dualTest (b : E) (i : α) := A.val (A.D i (A.green b))

theorem AngleModes.recover (b : E) (f : AngleTest) (d : α → ℂ)
    (h : ∀ i, HasDerivAt (fun t => ρ.moment (A.dualTest b i) (reangle (G.rot i t) f))
      (d i) 0) : ρ.moment (A.val b) f = ∑ i, d i := by
  have e (i) := G.parts ρ i (h i) (A.slope_zero i (A.D i (A.green b)))
  rw [ρ.swap,← A.poisson b,map_neg,map_sum]
  simp_rw [e,Finset.sum_neg_distrib,neg_neg]

def AngleModes.expansion : AngularExpansion UnitSphere₃ E E where
  μ := ρ.μ
  prob := ρ.prob
  ev := A.eval
  int := A.eval_int
  zero := A.mean_zero
  d := LinearMap.id
  arc x y := by
    refine ⟨fun t => A.eval x + t • (A.eval y - A.eval x),
      fun _ => A.eval y - A.eval x,by simp,by simp,fun t => ?_⟩
    simpa using (((hasDerivAt_id' t).smul_const (A.eval y - A.eval x)).const_add (A.eval x))

omit [Fintype α] in
theorem AngleModes.lift (ω : UnitSphere₃) :
    A.expansion.lift ω = A.eval ω := A.expansion.evaluation ω

#print axioms XuGap.AngleModes.recover
#print axioms XuGap.AngleModes.lift

end XuGap
