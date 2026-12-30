import WkDiffer
import WkTime
import WkAction
import WkPrimitive

/-!
# From the continuity equation to exact profile independence
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

open LocalStress

theorem drop_time (s : Seed T) {J : Fin 4 → T.L}
    (k : ∑ μ, T.der μ (J μ) = 0) (l : Local T J)
    {ρ : ℝ} {h f : Test} (d : InDiamond ρ h)
    {Φ : ℝ → ℂ} (a : Plateau ρ f Φ) (V : T.L) :
    act T V h (T.field (J 0) (spatialDer 0 f)) = 0 := by
  have m := congrArg (act T V h) (time_component s J k f)
  rw [map_smul,map_sum] at m
  have z (j : Fin 3) := l (separated d (outside_space a j)) V j.succ
  simp_rw [z, Finset.sum_const_zero] at m
  exact (smul_eq_zero.mp m).resolve_left (neg_ne_zero.mpr I_ne_zero)

theorem independent (s : Seed T) {J : Fin 4 → T.L}
    (k : ∑ μ, T.der μ (J μ) = 0) (l : Local T J)
    {ρ : ℝ} {h f g : Test} (d : InDiamond ρ h)
    {η θ : ℝ → ℂ} (a : Plateau ρ f η) (b : Plateau ρ g θ)
    (u : ContDiff ℝ ∞ η) (v : HasCompactSupport η) (m : (∫ t, η t) = 1)
    (u' : ContDiff ℝ ∞ θ) (v' : HasCompactSupport θ) (m' : (∫ t, θ t) = 1) (V : T.L) :
    act T V h (T.field (J 0) f) = act T V h (T.field (J 0) g) := by
  obtain ⟨w,Φ,p,r⟩ := primitive_difference (ρ := ρ) u v m u' v' m'
  have e : Plateau ρ (f - g - spatialDer 0 w) 0 := by
    intro x hx
    have y := inside_time (η := fun t => η t - θ t) p r x hx
    change f x - g x - spatialDer 0 w x = 0
    rw [a x hx,b x hx,y,sub_self]
  have z := l (separated d e) V 0
  rwa [map_sub,map_sub,map_sub,map_sub,drop_time s k l d p,sub_zero,sub_eq_zero] at z

#print axioms WeakWard.drop_time
#print axioms WeakWard.independent
end WeakWard
