import HeldChart.Basis
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Read the three imaginary quaternion coordinates in the original color order. The derivative of this real chart at zero is the identity. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff

def vector : Mat2 →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun U := ![(U 0 1).im, (U 0 1).re, (U 0 0).im]
    map_add' U V := by
      ext i
      fin_cases i <;> simp
    map_smul' c U := by
      ext i
      fin_cases i <;> simp }

theorem vector_lie (x : Fin 3 → ℝ) : vector (lie x) = x := by
  rw [entries]
  ext i
  fin_cases i <;> simp [vector]

def coordinates (x : Fin 3 → ℝ) := vector (fundamental (link x))

theorem origin : coordinates 0 = 0 := by
  rw [coordinates,link_zero]
  change vector 1 = 0
  ext i
  fin_cases i <;> simp [vector]

theorem smooth_exp : ContDiff ℝ ∞ (exp : Mat2 → Mat2) :=
  contDiff_iff_contDiffAt.mpr fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt

theorem smooth_coordinates : ContDiff ℝ ∞ coordinates :=
  vector.contDiff.comp (smooth_exp.comp lie.contDiff)

theorem tangent : HasFDerivAt coordinates
    (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) 0 := by
  have a : HasFDerivAt exp (1 : Mat2 →L[ℝ] Mat2) (lie 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  have b := vector.hasFDerivAt.comp (0 : Fin 3 → ℝ) (a.comp 0 lie.hasFDerivAt)
  have e : vector.comp ((1 : Mat2 →L[ℝ] Mat2).comp lie) =
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) := by
    ext x : 1
    exact vector_lie x
  rw [← e]
  exact b

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.vector
#print axioms XuGap.HeldChart.vector_lie
#print axioms XuGap.HeldChart.coordinates
#print axioms XuGap.HeldChart.origin
#print axioms XuGap.HeldChart.smooth_exp
#print axioms XuGap.HeldChart.smooth_coordinates
#print axioms XuGap.HeldChart.tangent
