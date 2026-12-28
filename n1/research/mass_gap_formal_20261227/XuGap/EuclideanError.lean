import XuGap.AngularError
import XuGap.SmallMoments
import XuGap.DisplacedDegree

/-!
# The finite set of angular error moments required for the collision proof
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
variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P₀ : Separated I V}
    {A₀ : SiteData I V} {O : WilsonTable E V} {v w : V}

def SiteData.rate (b : Bool) (t : ℝ) := if b then radiusC t else 1

def SiteData.moments (P₀ : Separated I V) (A₀ : SiteData I V)
    (Y : ModePolynomial A) (O : WilsonTable E V) (b : Bool) (v w : V) :=
  ∀ k, ReadsDegree (if b then Y.order+1 else Y.order)
    (ρ.smallTests (O.angularError A P₀ A₀ v w k) (SiteData.rate b))

variable {Y}

theorem SiteData.moments.weak (h : SiteData.moments P₀ A₀ Y O false v w) :
    O.weak A P₀ A₀.angular v w := by
  intro k z hz
  have a := h k
  have e : z ∈ ρ.smallTests (O.angularError A P₀ A₀ v w k) (SiteData.rate false) := by
    rcases hz with rfl|⟨f,rfl⟩
    · exact a.one
    exact Y.read_test a f
  change Tendsto (fun t => SiteData.rate false t *
    ρ.moment (O.angularError A P₀ A₀ v w k t) z) atTop (𝓝 0) at e
  simpa only [SiteData.rate,Bool.false_eq_true,if_false,one_mul,
    O.angularError_moment A P₀ A₀ v w k] using e

theorem SiteData.moments.weighted (axes : G.coordinate)
    (h : SiteData.moments P₀ A₀ Y O true v w) :
    O.weighted A P₀ A₀.angular v w := by
  intro k f i j
  have e := Y.read_dual axes (h k) f i j
  change Tendsto (fun t => radiusC t * ρ.moment (O.angularError A P₀ A₀ v w k t)
    (G.probe (A.dualTest f i) i j 0)) atTop (𝓝 0) at e
  simp_rw [O.angularError_moment A P₀ A₀ v w k] at e
  exact e

#print axioms XuGap.SiteData.moments.weak
#print axioms XuGap.SiteData.moments.weighted

end XuGap
