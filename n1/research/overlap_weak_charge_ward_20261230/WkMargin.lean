import WkClaim
import ProfileMargin
import SpatialDistance

/-!
# The causal complement of a diamond
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

open LocalStress

theorem along {x : E4} {ρ : ℝ} (u : √(spaceSq x) < ρ + |x 0|) (j : Fin 4) :
    ∀ᶠ t : ℝ in 𝓝 0, let y := x + t • EuclideanSpace.single j (1 : ℝ); √(spaceSq y) < ρ + |y 0| := by
  let y := fun t : ℝ => x + t • EuclideanSpace.single j (1:ℝ)
  have c : Continuous y := by unfold y; fun_prop
  exact ((space_continuous.comp c).sqrt.continuousAt.eventually_lt
    (show Continuous (fun t => ρ + |y t 0|) by fun_prop).continuousAt
    (by simpa [y] using u))

theorem separated {ρ : ℝ} {f h : Test} (d : InDiamond ρ h)
    (a : Plateau ρ f 0) : Spacelike f h := by
  have s : tsupport f ⊆ {x : E4 | ρ + |x 0| ≤ √(spaceSq x)} := by
    refine closure_minimal ?_ (isClosed_le (by fun_prop) space_continuous.sqrt)
    intro x hx
    exact le_of_not_gt fun u => hx (a x u)
  intro x hx y hy
  have b : ρ + |x 0| ≤ √(spaceSq x) := s hx
  have m := norm_sub_norm_le (spatial x) (spatial y)
  rw [← spatial_sub, spatial_norm, spatial_norm, spatial_norm] at m
  have k : |x 0 - y 0| < √(spaceSq (x-y)) := by linarith [d y hy, abs_sub (x 0) (y 0)]
  exact (Real.lt_sqrt (abs_nonneg _)).mp k |>.trans_eq' (sq_abs _).symm

#print axioms WeakWard.along
#print axioms WeakWard.separated
end WeakWard
