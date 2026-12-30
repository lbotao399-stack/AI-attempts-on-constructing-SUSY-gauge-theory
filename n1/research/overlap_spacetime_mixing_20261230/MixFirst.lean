import MixRay
import MixLimit

/-!
# Boosting an asymptotic direction gives fixed translation rays
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT
namespace SpacetimeMixing

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem first_ray {ι : Type} {F : Filter ι} [F.NeBot] (U : PoincareRep H)
    (v z : H) {u : ι → ℝ} {X : ι → E4} {x : E4}
    (q : Weak F (fun i => U.trans (X i) v) z)
    (a : Tendsto u F (𝓝 0)) (b : Tendsto (fun i => u i • X i) F (𝓝 x))
    (j : Fin 3) : Fixed U z (mix j x) := by
  intro s
  apply displacement U v z q _ (scaled_limit a b j s)
  have h := (boost_cont j).continuousAt.tendsto.comp ((a.const_mul s).div_const 2)
  simpa only [mul_zero,zero_div,boost_zero,Function.comp_def] using h

theorem next_ray (U : PoincareRep H) {z : H} {x : E4} (a : Fixed U z x)
    (j : Fin 3) : Fixed U z (mix j x) :=
  first_ray U z z (constant_orbit U z a) tendsto_inv_atTop_zero (ray_normalization x) j

#print axioms SpacetimeMixing.first_ray
#print axioms SpacetimeMixing.next_ray
end SpacetimeMixing
