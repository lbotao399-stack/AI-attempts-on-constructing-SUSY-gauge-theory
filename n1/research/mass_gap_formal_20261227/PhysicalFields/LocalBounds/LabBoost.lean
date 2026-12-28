import LocalBounds.SlotPowers
import LocalBounds.AxisEigen
/-! Actual transposed boost on the charge slots. Rapidity t
corresponds to the energy parameter exp(-t), with opposite
weights on z and its determinant-one companion. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

def Compose.labBoost (z : Z) (t : ℝ) : SL2 :=
  spinTranspose (spinBoost (rayAxis z) (Real.exp (-t)))

theorem Compose.lab_boost_zero (hz : direction z 0 = 1) :
    labBoost z 0 = 1 := by
  rw [labBoost,neg_zero,Real.exp_zero,spin_boost_one (ray_axis_unit hz)]
  apply Subtype.ext
  exact Matrix.transpose_one

theorem Compose.lab_boost_add (hz : direction z 0 = 1) (a b : ℝ) :
    labBoost z (a+b) = labBoost z a * labBoost z b := by
  simp only [labBoost,neg_add_rev,Real.exp_add,
    spin_boost_product (ray_axis_unit hz) (Real.exp_pos _) (Real.exp_pos _)]
  apply Subtype.ext
  exact Matrix.transpose_mul _ _

theorem Compose.lab_boost_axis (hz : direction z 0 = 1) (t : ℝ) :
    dottedImage (labBoost z t) z = (Real.exp (t/2) : ℂ) • z := by
  have k := boost_eigenline hz (Real.exp_pos (-t))
  rw [packetWeight,Real.log_inv,Real.log_exp,neg_neg,← div_eq_mul_one_div] at k
  rw [dottedImage,labBoost,spin_transpose_twice]
  conv_rhs => rhs; rw [← k]
  rw [smul_smul,← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,
    Complex.ofReal_one,one_smul]

theorem Compose.spatial_companion (n : Spatial) (z : Z) :
    spinorProduct (spatialPauli n) (perp z) = -perp (spinorProduct (spatialPauli n) z) := by
  have h₀ : merge (0,n) 0 = 0 := rfl
  apply Prod.ext <;> simp [spinorProduct,spatialPauli,pauli,h₀,perp]
  ring

theorem Compose.lab_boost_partner (hz : direction z 0 = 1) (t : ℝ) :
    dottedImage (labBoost z t) (perp z) = (Real.exp (-(t/2)) : ℂ) • perp z := by
  let e := Real.exp (-t)
  have he : 0 < e := Real.exp_pos _
  have h : (boostMatrix (rayAxis z) (halfCosh e) (halfSinh e))ᴴ =
      boostMatrix (rayAxis z) (halfCosh e) (halfSinh e) := pauli_hermitian _
  have k : halfCosh e - halfSinh e = Real.exp (-(t/2)) := by
    rw [show halfCosh e - halfSinh e = Real.sqrt e by unfold halfCosh halfSinh; ring,
      Real.sqrt_eq_rpow,Real.rpow_def_of_pos he]
    dsimp only [e]
    rw [Real.log_exp,← div_eq_mul_one_div,neg_div]
  rw [dottedImage,labBoost,spin_transpose_twice,pullSpinor,spin_boost_val (ray_axis_unit hz) he,
    h,boost_spinor_product,spatial_companion,pauli_spinor,hz,Complex.ofReal_one,one_smul,
    smul_neg,← sub_eq_add_neg,← sub_smul,← Complex.ofReal_sub,k]

#print axioms XuGap.Compose.lab_boost_zero
#print axioms XuGap.Compose.lab_boost_add
#print axioms XuGap.Compose.lab_boost_axis
#print axioms XuGap.Compose.spatial_companion
#print axioms XuGap.Compose.lab_boost_partner
end XuGap
