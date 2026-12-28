import XuGap.CoordinateFrame

/-!
# Givens motions on the actual four-dimensional Euclidean space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {i j k : Fin 4}

def planeMove (i j : Fin 4) (t : ℝ) : Momentum →ₗ[ℝ] Momentum where
  toFun w := if i = j then w else
    w + ((Real.cos t-1)*w i + Real.sin t*w j) • euclidAxis i +
      ((Real.cos t-1)*w j - Real.sin t*w i) • euclidAxis j
  map_add' a b := by
    by_cases h : i = j
    · simp [h]
    simp only [if_neg h,PiLp.add_apply]
    module
  map_smul' c a := by
    by_cases h : i = j
    · simp [h]
    simp only [if_neg h,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
    module

theorem planeMove_diag (i : Fin 4) (t : ℝ) (w : Momentum) : planeMove i i t w = w := by
  simp [planeMove]

theorem planeMove_expand (h : i ≠ j) (t : ℝ) (w : Momentum) :
    planeMove i j t w =
      w + ((Real.cos t-1)*w i + Real.sin t*w j) • euclidAxis i +
      ((Real.cos t-1)*w j - Real.sin t*w i) • euclidAxis j := if_neg h

theorem planeMove_first (h : i ≠ j) (t : ℝ) (w : Momentum) :
    planeMove i j t w i = Real.cos t*w i + Real.sin t*w j := by
  simp [planeMove_expand h,euclidAxis_read,h.symm]
  ring

theorem planeMove_second (h : i ≠ j) (t : ℝ) (w : Momentum) :
    planeMove i j t w j = Real.cos t*w j - Real.sin t*w i := by
  simp [planeMove_expand h,euclidAxis_read,h]
  ring

theorem planeMove_other (hi : i ≠ k) (hj : j ≠ k) (t : ℝ) (w : Momentum) :
    planeMove i j t w k = w k := by
  by_cases e : i = j
  · rw [e,planeMove_diag]
  simp [planeMove_expand e,euclidAxis_read,hi,hj]

#print axioms XuGap.planeMove_diag
#print axioms XuGap.planeMove_expand
#print axioms XuGap.planeMove_first
#print axioms XuGap.planeMove_second
#print axioms XuGap.planeMove_other

end XuGap
