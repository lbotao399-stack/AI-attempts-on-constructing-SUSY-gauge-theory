import XuGap.SphereMoment

/-!
# Integration by parts along a finite family of rotational flows
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

attribute [local instance] sphere_compact

variable {α : Type}

structure SphereFlows (α : Type) where
  rot : α → ℝ → (Momentum ≃ₗᵢ[ℝ] Momentum)
  start : ∀ i v, rot i 0 v = v
  inv : ∀ i t, (rot i t).symm = rot i (-t)
  law : ∀ i t u v, rot i (t+u) v = rot i t (rot i u v)
  speed : α → Momentum →L[ℝ] Momentum
  deriv : ∀ i v, HasDerivAt (fun t => rot i t v) (speed i v) 0
  generates : ∀ f : AngleTest, (∀ i t ω, f (sphereTurn (rot i t) ω) = f ω) →
    ∀ x y, f x = f y

variable (G : SphereFlows α) (ρ : SphereLaw) (i : α)

def SphereFlows.component (j : Fin 4) : AngleTest :=
  ⟨fun ω => (G.speed i ω.val j : ℂ),by fun_prop⟩

theorem SphereFlows.origin (ω : UnitSphere₃) : sphereTurn (G.rot i 0) ω = ω :=
  Subtype.ext (G.start i _)

theorem SphereFlows.parts {f h g : AngleTest} {s : ℂ}
    (hf : HasDerivAt (fun t => ρ.moment h (reangle (G.rot i t) f)) s 0)
    (hg : HasDerivAt (fun t => reangle (G.rot i t) h) g 0) :
    ρ.moment f g = -s := by
  have a := ρ.weak_deriv g f hg
  have e : (fun t => ρ.moment h (reangle (G.rot i t) f)) =
      (fun t => ρ.moment f (reangle (G.rot i (-t)) h)) :=
    funext fun t => by rw [ρ.shift,G.inv]
  rw [e] at hf
  rw [← neg_zero] at a
  have b := a.scomp 0 (hasDerivAt_neg' (0:ℝ))
  rw [← b.unique hf,neg_one_smul,neg_neg]

#print axioms XuGap.SphereFlows.origin
#print axioms XuGap.SphereFlows.parts

end XuGap
