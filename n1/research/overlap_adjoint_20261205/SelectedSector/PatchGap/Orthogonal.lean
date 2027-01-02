import PatchGap.Color

/-! The real three-component rotations come from the original adjoint matrix, with the same color basis and trace normalization. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualU1GaugeAdmissionU01 Matrix

def rot (g : SU2) : Matrix (Fin 3) (Fin 3) ℝ := adjColor g

theorem rot_one : rot 1 = 1 := by
  ext i j
  apply Complex.ofReal_injective
  have h := congrFun (congrFun adjoint_one i) j
  simpa [rot,adMatrix,Matrix.one_apply,apply_ite (fun x : ℝ => (x:ℂ))] using h

theorem rot_inv (g : SU2) : rot g⁻¹ = (rot g)ᵀ := by
  ext i j
  apply Complex.ofReal_injective
  have h := congrFun (congrFun (adjoint_inverse g) i) j
  simpa [rot,adMatrix] using h

theorem rot_mul (g h : SU2) : rot (g*h) = rot g * rot h := by
  ext i j
  apply Complex.ofReal_injective
  have q := congrFun (congrFun (adjoint_mul g h) i) j
  simpa [rot,adMatrix,Matrix.mul_apply] using q

theorem orthogonal (g : SU2) : (rot g)ᵀ * rot g = 1 := by
  rw [← rot_inv,← rot_mul,inv_mul_cancel,rot_one]

theorem orthogonal_rows (g : SU2) : rot g * (rot g)ᵀ = 1 := by
  rw [← rot_inv,← rot_mul,mul_inv_cancel,rot_one]

theorem row_sum (g : SU2) (c : Fin 3) : ∑ i, (rot g c i)^2 = 1 := by
  have e := congrFun (congrFun (orthogonal_rows g) c) c
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,pow_two,Matrix.one_apply_eq] using e

theorem rot_le (g : SU2) (c i : Fin 3) : |rot g c i| ≤ 1 := by
  have a := (Finset.single_le_sum (f := fun j => (rot g c j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq (row_sum g c)
  exact abs_le.mpr (by constructor <;> nlinarith)

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.rot
#print axioms XuGap.PatchGap.rot_one
#print axioms XuGap.PatchGap.rot_inv
#print axioms XuGap.PatchGap.rot_mul
#print axioms XuGap.PatchGap.orthogonal
#print axioms XuGap.PatchGap.orthogonal_rows
#print axioms XuGap.PatchGap.row_sum
#print axioms XuGap.PatchGap.rot_le
