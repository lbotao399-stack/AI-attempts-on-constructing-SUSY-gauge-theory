import PositionMatch

/-!
# The two columns of the physical boost in the common spin frame
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

theorem pull_column (h : SL2) (z : UniformGradient.Z) :
    (h:Mat2)ᵀ.mulVecLin (components (bar z)) = components (bar (pullSpinor h z)) := by
  funext i
  fin_cases i <;> simp [components,bar,pullSpinor,spinorProduct,Matrix.mulVec,Matrix.vecMul,
    dotProduct,Fin.sum_univ_two,Complex.star_def] <;> ring

theorem partner_column (h : SL2) (herm : (h:Mat2)ᴴ = (h:Mat2)) (u : WeylPair) :
    (↑(h⁻¹) : Mat2)ᵀ.mulVecLin (spinPartner u) =
      spinPartner ((h:Mat2)ᵀ.mulVecLin u) := by
  conv_rhs => rw [← herm]
  rw [SpecialLinearGroup.coe_inv,adjugate_fin_two]
  funext i
  fin_cases i <;> simp [spinPartner,Matrix.mulVec,Matrix.vecMul,dotProduct,Fin.sum_univ_two,
    Complex.star_def] <;> ring

theorem boost_columns {z : UniformGradient.Z} {e : ℝ} (hz : direction z 0 = 1) (he : 0 < e) :
    let h := Compose.spinBoost (rayAxis z) e
    let u := components (bar z)
    (↑(h⁻¹) : Mat2)ᵀ.mulVecLin u = (Real.sqrt e : ℂ) • u ∧
    (↑(h⁻¹) : Mat2)ᵀ.mulVecLin (spinPartner u) = (Real.sqrt e : ℂ)⁻¹ • spinPartner u := by
  intro h u
  have a : (Real.sqrt e : ℂ) • (h:Mat2)ᵀ.mulVecLin u = u := by
    have b := boost_eigenline hz he
    rw [packet_half he] at b
    have k (c : ℝ) (y : UniformGradient.Z) :
        components (bar ((c:ℂ) • y)) = (c:ℂ) • components (bar y) := by
      funext i
      fin_cases i <;> simp [components,bar]
    rw [pull_column,← k,b]
  have herm : (h:Mat2)ᴴ = (h:Mat2) := by
    unfold h
    rw [spin_boost_val (ray_axis_unit hz) he]
    exact pauli_hermitian _
  constructor
  · conv_lhs => rw [← a,map_smul,redo_columns]
  have hn : (Real.sqrt e : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr he).ne'
  have d : (h:Mat2)ᵀ.mulVecLin u = (Real.sqrt e : ℂ)⁻¹ • u :=
    (eq_inv_smul_iff₀ hn).mpr a
  rw [partner_column h herm,d]
  funext i
  fin_cases i <;> simp [spinPartner]

#print axioms XuGap.EnergyUnits.pull_column
#print axioms XuGap.EnergyUnits.partner_column
#print axioms XuGap.EnergyUnits.boost_columns
end EnergyUnits
end XuGap
