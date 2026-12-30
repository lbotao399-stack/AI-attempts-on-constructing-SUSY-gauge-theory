import MixAxis

/-!
# Orbits of a nonzero direction under the infinitesimal boosts
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT
namespace SpacetimeMixing

theorem mix_smul (j : Fin 3) (r : ℝ) (x : E4) :
    mix j (r • x) = r • mix j x := by
  simp [mix,smul_add,smul_smul]

theorem plane_smul (j : Fin 3) (r : ℝ) (x : E4) :
    plane j (r • x) = r • plane j x := by
  simp [plane,smul_add,smul_smul]

theorem mix_time (j : Fin 3) : mix j (axis 0) = axis j.succ := by
  simp [mix,axis_apply,Ne.symm (Fin.succ_ne_zero j)]

theorem mix_space (j : Fin 3) : mix j (axis j.succ) = axis 0 := by
  simp [mix,axis_apply,Ne.symm (Fin.succ_ne_zero j)]

theorem cross (j k : Fin 3) (e : j ≠ k) (x : E4) :
    mix k (mix j x) = x j.succ • axis k.succ := by
  simp [mix,PiLp.add_apply,PiLp.smul_apply,axis_apply,Ne.symm (Fin.succ_ne_zero j),e,Ne.symm e]

theorem split (x : E4) : x = ∑ i, x i • axis i := by
  ext j
  fin_cases j <;> simp [Fin.sum_univ_four,axis_apply]

#print axioms SpacetimeMixing.mix_smul
#print axioms SpacetimeMixing.plane_smul
#print axioms SpacetimeMixing.mix_time
#print axioms SpacetimeMixing.mix_space
#print axioms SpacetimeMixing.cross
#print axioms SpacetimeMixing.split
end SpacetimeMixing
