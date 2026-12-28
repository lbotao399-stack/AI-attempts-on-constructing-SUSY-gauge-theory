import XuGap.AngularTranslation

/-!
# Relative translations on the two slots give a continuous angular velocity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
namespace XuGap
attribute [local instance] sphere_compact

variable {α : Type} (G : SphereFlows α) (ρ : SphereLaw) (i : α) (h f y : AngleTest)
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (Q : Fin 4 → Module.End ℂ V) (L : SpherePair V) (t : ℝ) (v w : V)

def SphereFlows.drift : AngleTest :=
  ∑ j, G.probe 1 i j t * (L (Q j v) w - L v (Q j w))

theorem SphereFlows.drift_apply (ω : UnitSphere₃) :
    G.drift i Q L t v w ω = ∑ j,
      wickHalf t j * (G.speed i ω.val j:ℂ) * (L (Q j v) w ω - L v (Q j w) ω) := by
  simp only [drift,ContinuousMap.sum_apply,ContinuousMap.mul_apply,ContinuousMap.sub_apply,
    probe_apply,ContinuousMap.one_apply,one_mul]

theorem SphereFlows.probe_moment (j : Fin 4) :
    ρ.moment h (G.probe 1 i j t * f) = ρ.moment (G.probe h i j t) f := by
  apply integral_congr_ae
  filter_upwards with ω
  simp only [ContinuousMap.mul_apply,probe_apply,ContinuousMap.one_apply]
  ring

theorem SphereFlows.drift_moment :
    ρ.moment h (G.drift i Q L t v w) =
       ∑ j, pairDrift (ρ.pair (G.probe h i j t) L) (Q j) v w := by
  simp only [drift,map_sum,G.probe_moment,map_sub,pairDrift,SphereLaw.pair_apply]

#print axioms XuGap.SphereFlows.drift_apply
#print axioms XuGap.SphereFlows.probe_moment
#print axioms XuGap.SphereFlows.drift_moment

end XuGap
