import PhysicalWindows.Chain
import XuGap.ActualU1AdjointAlgebraU01

/-! The original real i-Pauli projection factors through the skew part. Every derivative below is a real derivative. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

def coord (c : Fin 3) : Mat2 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun U := colorCoeff U c
    map_add' A B := colorCoeff_add _ _ _
    map_smul' r A := by
      change colorCoeff (r • A) c = r * colorCoeff A c
      exact colorCoeff_smul _ _ _ }

theorem coord_basis (c i : Fin 3) :
    coord c (colorBasis i) = if c = i then 1 else 0 := colorCoeff_basis c i

theorem coord_star (c : Fin 3) (U : Mat2) : coord c (star U) = -coord c U := by
  change colorCoeff (star U) c = -colorCoeff U c
  obtain ⟨h₀,h₁,h₂⟩ := colorCoeff_formula (star U)
  obtain ⟨k₀,k₁,k₂⟩ := colorCoeff_formula U
  fin_cases c
  · change colorCoeff (star U) 0 = -colorCoeff U 0
    rw [h₀,k₀]
    simp
    ring
  · change colorCoeff (star U) 1 = -colorCoeff U 1
    rw [h₁,k₁]
    simp
    ring
  change colorCoeff (star U) 2 = -colorCoeff U 2
  rw [h₂,k₂]
  simp
  ring

theorem skew (c : Fin 3) (M : Mat2) :
    colorCoeff ((1/2:ℂ) • (M-star M)) c = coord c M := by
  rw [show (1/2:ℂ) • (M-star M) = (1/2:ℝ) • (M-star M) by
    ext i j
    simp [Complex.real_smul]]
  change coord c ((1/2:ℝ) • (M-star M)) = _
  rw [map_smul,map_sub,coord_star,smul_eq_mul]
  ring

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.coord
#print axioms XuGap.PatchGap.coord_basis
#print axioms XuGap.PatchGap.coord_star
#print axioms XuGap.PatchGap.skew
