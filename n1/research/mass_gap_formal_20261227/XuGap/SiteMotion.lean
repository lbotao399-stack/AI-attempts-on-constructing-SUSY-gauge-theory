import XuGap.SiteData
import XuGap.SeparatedVelocity

/-!
# Euclidean site derivatives imply the integrated infinitesimal rotation law
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
namespace XuGap


attribute [local instance] sphere_compact
variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P₀ : Separated I V}
    {Q : Fin 4 → Module.End ℂ V} {δ t : ℝ}
variable (A₀ : SiteData I V)

def SiteData.positionLaw (Q : Fin 4 → Module.End ℂ V) :=
  ∀ k x, separatedAt (A₀.radius k) x → ∀ v w j,
    let d := fderiv ℝ (fun y => A₀.obs k y v w) x
    d (euclidAxis j,0) = wickPhase j * A₀.obs k x (Q j v) w ∧
    d (0,euclidAxis j) = wickPhase j * A₀.obs k x v (Q j w)

variable {α : Type} (G : SphereFlows α) (ρ : SphereLaw) {A₀}

theorem SiteData.positionLaw.turn (a : A₀.positionLaw Q) (k : I)
    (e : Real.exp (-t)/2 < A₀.radius k) (v w : V) (i : α) (h : AngleTest) :
    HasDerivAt (fun r => ρ.moment h (reangle (G.rot i r) (A₀.angular k t v w)))
      (∑ j, pairDrift (ρ.pair (G.probe h i j t) (A₀.angular k t)) (Q j) v w) 0 := by
  let f := fun x => A₀.obs k x v w
  let D := fun ω : UnitSphere₃ => fderiv ℝ f (relativeSite t ω.val)
  let K := fun ω => (D ω).comp (relativeSite t)
  apply relativeVelocity_moment G ρ (f := f ∘ relativeSite t) (K := K)
  · exact fun ω => (A₀.angular_apply k e v w ω).symm
  · intro ω
    exact (A₀.smooth _ _ (relativeSite_small e ω) v w).hasFDerivAt.comp _
      (relativeSite t).hasFDerivAt
  intro ω y
  apply relativeVelocity_read (D ω)
  · intro j
    rw [A₀.angular_apply _ e]
    exact (a _ _ (relativeSite_small e ω) v w j).1
  intro j
  rw [A₀.angular_apply _ e]
  exact (a _ _ (relativeSite_small e ω) v w j).2

#print axioms XuGap.SiteData.positionLaw.turn

end XuGap
