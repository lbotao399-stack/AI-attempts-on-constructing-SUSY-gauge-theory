import NativeSquare
import SphereChord
import ColorColumn

/-!
# Exact curvature slots in the three original color directions
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 (Mat)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 advance fundamental colorBasis)
open XuGap.ActualMagneticSignedPaths (Step)
variable {n : ℕ} [NeZero n]

def lieSlot (g : SU2) : Fin 3 → ℝ :=
  ![(fundamental g 0 1).im,(fundamental g 0 1).re,(fundamental g 0 0).im]

theorem lie_matrix (g : SU2) :
    (2:ℕ) • basisMat (fun k => (lieSlot g k:ℂ)) = fundamental g - (fundamental g)ᴴ := by
  have h := special_paired g
  rw [two_smul,basisMat,Fin.sum_univ_three]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [lieSlot,colorBasis,Matrix.conjTranspose_apply,h.1,h.2] <;> ring

theorem lie_unit (g : SU2) (k : Fin 3) : |lieSlot g k| ≤ 1 := by
  fin_cases k
  · exact row_bound g 3
  · exact row_bound g 2
  · exact row_bound g 1

theorem lie_chord (g : SU2) (k : Fin 3) : |lieSlot g k| ≤ ‖fundamental g-1‖ := by
  have e (j : Fin 4) : (rowFour g j - rowFour 1 j)^2 ≤ ‖fundamental g - 1‖^2 := by
    have b := row_distance g 1
    rw [show fundamental 1 = (1:Mat) from rfl] at b
    rw [b]
    exact Finset.single_le_sum (f := fun i => (rowFour g i - rowFour 1 i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs]
  fin_cases k
  · simpa [lieSlot,rowFour,show fundamental 1 = (1:Mat) from rfl] using e 3
  · simpa [lieSlot,rowFour,show fundamental 1 = (1:Mat) from rfl] using e 2
  · simpa [lieSlot,rowFour,show fundamental 1 = (1:Mat) from rfl] using e 1

theorem based_chord (g u : SU2) (k : Fin 3) :
    |lieSlot (g*u*g⁻¹) k| ≤ ‖fundamental u-1‖ := by
  refine (lie_chord _ _).trans ?_
  have b := conjugate_chord (unitaryLink u) (unitaryLink 1) (unitaryLink g) (special_link _)
  have inv : unitaryLink g⁻¹ = (unitaryLink g)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [←unitary_product,mul_inv_cancel]
    exact Units.ext rfl
  rw [←inv,←unitary_product,←unitary_product,←unitary_product,←unitary_product,mul_one,
    mul_inv_cancel] at b
  exact b

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.lie_matrix
#print axioms XuGap.MagneticGrid.lie_unit
#print axioms XuGap.MagneticGrid.lie_chord
#print axioms XuGap.MagneticGrid.based_chord
