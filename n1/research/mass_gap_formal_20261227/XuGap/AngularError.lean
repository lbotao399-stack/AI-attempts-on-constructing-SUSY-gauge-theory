import XuGap.SiteData
import XuGap.WeakPair
import XuGap.AngularMonomial

/-!
# The actual error of a Wilson table against a separated spectator
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
namespace XuGap
attribute [local instance] sphere_compact

variable {n m : ℕ} {D : Submodule ℂ AngleTest}
variable {G : SphereFlows PlanePair} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : AngleModes ρ G E}
variable (A)
variable {V I : Type} [AddCommGroup V] [Module ℂ V] (P₀ : Separated I V)
    (A₀ : SiteData I V) (O : WilsonTable E V) (v w : V) (k : I) (t : ℝ)

def WilsonTable.prediction : AngleTest :=
  ⟨fun ω => O.observed P₀ k v w t (1,A.eval ω),
    (O.observed P₀ k v w t).toContinuousLinearMap.continuous.comp
      (continuous_const.prodMk A.cont)⟩

def WilsonTable.angularError : AngleTest :=
  A₀.angular k t v w - O.prediction A P₀ v w k t

theorem WilsonTable.angularError_apply (h : Real.exp (-t)/2 < A₀.radius k) (ω : UnitSphere₃) :
    O.angularError A P₀ A₀ v w k t ω =
      A₀.obs k (relativeSite t ω.val) v w - P₀.eval k (O.value v w (1,A.eval ω) t) := by
  rw [angularError,ContinuousMap.sub_apply,A₀.angular_apply _ h,← O.observe]
  rfl

theorem WilsonTable.angularError_moment (h : AngleTest) :
    ρ.moment (O.angularError A P₀ A₀ v w k t) h =
    (∫ ω, h ω * A₀.angular k t v w ω ∂ρ.μ) -
      (∫ ω, h ω * P₀.eval k (O.value v w (1,A.eval ω) t) ∂ρ.μ) := by
  have e : ρ.moment (O.angularError A P₀ A₀ v w k t) h =
      ρ.moment h (O.angularError A P₀ A₀ v w k t) := by
    apply integral_congr_ae
    filter_upwards with ω
    rw [mul_comm]
  rw [e,angularError,map_sub]
  simp_rw [← O.observe]
  rfl

#print axioms XuGap.WilsonTable.angularError_apply
#print axioms XuGap.WilsonTable.angularError_moment

end XuGap
