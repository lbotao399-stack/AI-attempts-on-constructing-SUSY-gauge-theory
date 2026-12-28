import XuGap.EuclideanSites
import XuGap.FlowVelocity
import XuGap.OrbitMoment

/-!
# From point derivatives to the weak angular velocity, before taking any limit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (Q : Fin 4 → Module.End ℂ V) (L : SpherePair V) (t : ℝ) (v w : V)

def relativeVelocity (ω : UnitSphere₃) (y : Momentum) :=
  ∑ j, wickHalf t j * (y j:ℂ) * (L (Q j v) w ω - L v (Q j w) ω)

variable {Q L t v w}

theorem relativeVelocity_read (D : Momentum × Momentum →L[ℝ] ℂ) (ω : UnitSphere₃)
    (hl : ∀ j, D (euclidAxis j,0) = wickPhase j * L (Q j v) w ω)
    (hr : ∀ j, D (0,euclidAxis j) = wickPhase j * L v (Q j w) ω)
    (y : Momentum) :
    D (relativeSite t y) = relativeVelocity Q L t v w ω y := by
  rw [relativeVelocity]
  conv_lhs => rw [← euclid_sum_axes y]
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,relativeSite_axis,hl,hr,Complex.real_smul,Complex.real_smul]
  unfold wickHalf wickPhase
  ring

variable {α : Type} (G : SphereFlows α) (ρ : SphereLaw)

theorem relativeVelocity_moment {f : Momentum → ℂ}
    {K : UnitSphere₃ → Momentum →L[ℝ] ℂ}
    (hf : ∀ ω : UnitSphere₃, f ω.val = L v w ω)
    (hd : ∀ ω, HasFDerivAt f (K ω) ω.val)
    (hv : ∀ ω y, K ω y = relativeVelocity Q L t v w ω y) (i : α) (h : AngleTest) :
    HasDerivAt (fun r => ρ.moment h (reangle (G.rot i r) (L v w)))
      (∑ j, pairDrift (ρ.pair (G.probe h i j t) L) (Q j) v w) 0 := by
  rw [← G.drift_moment]
  apply G.moment_deriv
  intro ω r
  rw [G.drift_apply]
  have a := G.observe i _ hf hd ω r
  rw [hv] at a
  exact a

#print axioms XuGap.relativeVelocity_read
#print axioms XuGap.relativeVelocity_moment

end XuGap
