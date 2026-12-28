import XuGap.PointFirst

/-!
# The determinant of the two dotted charges in Xu §4
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}

variable {y z : WeylPair} (e : y 0 * z 1 - y 1 * z 0 = 1)

include e in
theorem HookFrame.oriented (R : HookFrame V) (v : V) :
    R.q z (R.q y v) = R.bar 1 (R.bar 0 v) := by
  have sq (i : Fin 2) : R.bar i (R.bar i v) = 0 := by
    have a := R.square i i v
    rw [← two_smul ℂ] at a
    exact (smul_eq_zero.mp a).resolve_left two_ne_zero
  have a := eq_neg_of_add_eq_zero_left (R.square 0 1 v)
  simp only [HookFrame.q,spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    sq,a,smul_zero,zero_add,add_zero]
  calc
    _ = (y 0 * z 1 - y 1 * z 0) • R.bar 1 (R.bar 0 v) := by module
    _ = _ := by rw [e,one_smul]

include e in
theorem HookFrame.oriented_trace (R : HookFrame V) (i : Fin 2) :
    R.q y (R.j i z) - R.q z (R.j i y) =
    R.bar 0 (R.J i 1) - R.bar 1 (R.J i 0) := by
  calc
    _ = (y 0 * z 1 - y 1 * z 0) • (R.bar 0 (R.J i 1) - R.bar 1 (R.J i 0)) := by
      simp only [HookFrame.q,HookFrame.j,spinEval,LinearMap.add_apply,
        LinearMap.smul_apply,map_add,map_smul]
      module
    _ = _ := by rw [e,one_smul]

variable {s : V} (h : PointScalar F s)

include e h in
theorem PointScalar.polar_first (i j : Fin 2) :
    F.rightHook.q z ((-1/(2*F.cX)) • F.rightHook.q y (F.J i j)) = F.deriv i j s := by
  rw [map_smul,HookFrame.oriented e,← map_smul]
  exact h.first i j

include e h in
theorem PointScalar.polar_minus (i : Fin 2) :
    (-1/(2*F.cX)) • F.rightHook.q y (F.rightHook.j i z) =
    (1/2:ℂ) • F.Q i s + (-1/(2*F.cX)) • F.rightHook.q z (F.rightHook.j i y) := by
  have r := F.rightHook.oriented_trace e i
  change _ = F.bar 0 (F.J i 1) - F.bar 1 (F.J i 0) at r
  linear_combination (norm := module) (-1/(2*F.cX)) • r + h.minus i

#print axioms XuGap.HookFrame.oriented
#print axioms XuGap.HookFrame.oriented_trace
#print axioms XuGap.PointScalar.polar_first
#print axioms XuGap.PointScalar.polar_minus

end XuGap
