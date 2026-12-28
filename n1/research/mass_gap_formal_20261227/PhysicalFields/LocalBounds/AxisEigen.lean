import LocalBounds.RayAxis
import LocalBounds.PointWeight

/-!
On the line spanned by the probe spinor the contragredient action
is multiplication by the inverse of the half-weight coefficient.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix MatrixGroups ComplexConjugate InnerProductSpace
namespace XuGap
open Spectral Compose UniformGradient
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul

variable {L : Finset UniformGradient.Chart} {z : UniformGradient.Z} {e : ℝ}


theorem Compose.boost_spinor_product (n : Spatial) (a b : ℝ) (z : UniformGradient.Z) :
    spinorProduct (boostMatrix n a b) z =
      (a:ℂ) • z + (b:ℂ) • spinorProduct (spatialPauli n) z := by
  rw [boost_matrix_formula]
  apply Prod.ext <;> simp [spinorProduct,Matrix.one_apply,Complex.real_smul] <;> ring

theorem Compose.packet_half (he : 0 < e) :
    packetWeight (1/2) e = (Real.sqrt e : ℂ) := by
  rw [packetWeight,Real.log_inv,neg_mul,neg_neg,Real.sqrt_eq_rpow,Real.rpow_def_of_pos he]

theorem Compose.boost_eigenline (hz : direction z 0 = 1) (he : 0 < e) :
    packetWeight (1/2) e • pullSpinor (spinBoost (rayAxis z) e) z = z := by
  have h : (boostMatrix (rayAxis z) (halfCosh e) (halfSinh e))ᴴ =
      boostMatrix (rayAxis z) (halfCosh e) (halfSinh e) := pauli_hermitian _
  have hs : Real.sqrt e * (halfCosh e + halfSinh e) = 1 := by
    rw [show halfCosh e + halfSinh e = (Real.sqrt e)⁻¹ by
      unfold halfCosh halfSinh
      ring, mul_inv_cancel₀ (Real.sqrt_pos.mpr he).ne']
  rw [pullSpinor,spin_boost_val (ray_axis_unit hz) he,h,boost_spinor_product,pauli_spinor,
    hz,Complex.ofReal_one,one_smul,← add_smul,packet_half he,smul_smul,
    ← Complex.ofReal_add,← Complex.ofReal_mul,hs,Complex.ofReal_one,one_smul]

#print axioms XuGap.Compose.boost_spinor_product
#print axioms XuGap.Compose.packet_half
#print axioms XuGap.Compose.boost_eigenline
end XuGap
