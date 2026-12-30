import GoT.Defs

/-!
# The three infinitesimal boosts on real spacetime
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT
namespace SpacetimeMixing

def axis (i : Fin 4) : E4 := EuclideanSpace.single i 1

theorem axis_apply (i j : Fin 4) : axis i j = if j = i then 1 else 0 := by
  simp [axis, EuclideanSpace.single_apply,eq_comm]

def mix (j : Fin 3) (x : E4) : E4 :=
  x j.succ • axis 0 + x 0 • axis j.succ

def plane (j : Fin 3) (x : E4) : E4 :=
  x 0 • axis 0 + x j.succ • axis j.succ

theorem mix_cont (j : Fin 3) : Continuous (mix j) := by
  unfold mix
  fun_prop

theorem plane_cont (j : Fin 3) : Continuous (plane j) := by
  unfold plane
  fun_prop

#print axioms SpacetimeMixing.axis
#print axioms SpacetimeMixing.axis_apply
#print axioms SpacetimeMixing.mix
#print axioms SpacetimeMixing.plane
#print axioms SpacetimeMixing.mix_cont
#print axioms SpacetimeMixing.plane_cont
end SpacetimeMixing
