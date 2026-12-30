import MixMove
import MixOrbit
import MixFixed

/-!
# Weak limits along an invariant ray
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT
namespace SpacetimeMixing

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem constant_orbit (U : PoincareRep H) (z : H) {x : E4} (a : Fixed U z x) :
    Weak atTop (fun n : ℝ => U.trans (n • x) z) z := by
  intro w
  simp only [a _]
  exact tendsto_const_nhds

theorem ray_normalization (x : E4) :
    Tendsto (fun n : ℝ => n⁻¹ • n • x) atTop (𝓝 x) := by
  apply (tendsto_const_nhds (x := x)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  simp [smul_smul,inv_mul_cancel₀ hn.ne']

#print axioms SpacetimeMixing.constant_orbit
#print axioms SpacetimeMixing.ray_normalization
end SpacetimeMixing
