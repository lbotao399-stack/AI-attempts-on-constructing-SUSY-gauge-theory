import TurnSite

/-!
# Three rotations with an exact color sum
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix MeasureTheory Filter Topology
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Mat2 Link fundamental traceReal gaugeHaar
  coord advance adjColor colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_one adjoint_mul adjoint_inverse
  adjoint_unitaryL adjoint_unitaryR)
variable {c s r y : ℝ}
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_inv fundamental_trace_le fundamental_add_star)
open XuGap.ActualU1AdjointAlgebraU01 (colorBasis_skew colorBasis_trace colorCoeff
  adjColor_eq_colorCoeff colorCoeff_add colorCoeff_smul colorCoeff_basis)
def quaternionAxis (c s : ℝ) (i : Fin 3) : Mat2 :=
  (c:ℂ) • (1:Mat2) + (s:ℂ) • colorBasis i

theorem quaternionAxis.conj_eq (c s : ℝ) (i : Fin 3) :
    star (quaternionAxis c s i) = (c:ℂ) • (1:Mat2) - (s:ℂ) • colorBasis i := by
  simp [quaternionAxis,colorBasis_skew,sub_eq_add_neg]

theorem colorBasis_sq (i : Fin 3) : colorBasis i * colorBasis i = -(1:Mat2) := by
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    norm_num [colorBasis,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

theorem quaternionAxis.unit (h : c^2+s^2 = 1) (i : Fin 3) :
    star (quaternionAxis c s i) * quaternionAxis c s i = 1 := by
  rw [quaternionAxis.conj_eq,quaternionAxis]
  simp only [Matrix.sub_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,colorBasis_sq,smul_neg,smul_smul,mul_comm (s:ℂ) (c:ℂ)]
  have e : (c:ℂ)*c+(s:ℂ)*s=1 := by exact_mod_cast (by nlinarith : c*c+s*s=1)
  simp only [smul_sub,smul_neg,smul_smul,mul_comm (s:ℂ) (c:ℂ)]
  calc
    _ = ((c:ℂ)*c) • (1:Mat2)+((s:ℂ)*s) • (1:Mat2) := by abel
    _ = _ := by rw [← add_smul,e,one_smul]

theorem quaternionAxis.det (h : c^2+s^2 = 1) (i : Fin 3) :
    Matrix.det (quaternionAxis c s i) = 1 := by
  have e : (c:ℂ)^2+(s:ℂ)^2=1 := by exact_mod_cast h
  fin_cases i <;> simp [quaternionAxis,colorBasis,Matrix.det_fin_two] <;>
    linear_combination (norm := ring_nf) e <;> simp [Complex.I_sq]

def pauliTurn (h : c^2+s^2 = 1) (i : Fin 3) : SU2 :=
  ⟨⟨quaternionAxis c s i,Matrix.mem_unitaryGroup_iff'.mpr (quaternionAxis.unit h i)⟩,
    quaternionAxis.det h i⟩

theorem pauliTurn.trace (h : c^2+s^2 = 1) (i : Fin 3) :
    traceReal (fundamental (pauliTurn h i)) = 2*c := by
  change traceReal (quaternionAxis c s i) = _
  simp [traceReal,quaternionAxis,Matrix.trace_smul,colorBasis_trace,mul_comm]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.quaternionAxis.conj_eq
#print axioms XuGap.MagneticGrid.Centered.colorBasis_sq
#print axioms XuGap.MagneticGrid.Centered.quaternionAxis.unit
#print axioms XuGap.MagneticGrid.Centered.quaternionAxis.det
#print axioms XuGap.MagneticGrid.Centered.pauliTurn.trace

/-!
# The exact squared displacement of the adjoint color triplet
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix MeasureTheory Filter Topology
open scoped ENNReal
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Mat2 Link fundamental traceReal gaugeHaar
  coord advance adjColor colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_one adjoint_mul adjoint_inverse
  adjoint_unitaryL adjoint_unitaryR)
variable {c s r y : ℝ}
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_inv fundamental_trace_le fundamental_add_star)
open XuGap.ActualU1AdjointAlgebraU01 (colorBasis_skew colorBasis_trace colorCoeff
  adjColor_eq_colorCoeff colorCoeff_add colorCoeff_smul colorCoeff_basis)
open XuGap.ActualU1AdjointAlgebraU01 (Mat3)
theorem triple_color (i j : Fin 3) :
    colorBasis i * colorBasis j * colorBasis i =
      if i = j then -colorBasis j else colorBasis j := by
  fin_cases i <;> fin_cases j <;> ext k l <;> fin_cases k <;> fin_cases l <;>
    norm_num [colorBasis,Matrix.mul_apply,Fin.sum_univ_two]

theorem pauliTurn.symmetric (h : c^2+s^2 = 1) (i j : Fin 3) :
    let M := fundamental (pauliTurn h i)
    M * colorBasis j * star M + star M * colorBasis j * M =
      ((if i = j then 2 else 2-4*s^2 : ℝ):ℂ) • colorBasis j := by
  have e : (c:ℂ)^2+(s:ℂ)^2=1 := by exact_mod_cast h
  change quaternionAxis c s i * _ * star (quaternionAxis c s i) +
    star (quaternionAxis c s i) * _ * quaternionAxis c s i = _
  rw [quaternionAxis.conj_eq,quaternionAxis]
  simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,triple_color]
  have u : (2:ℂ) = 2*(c:ℂ)^2 + 2*(s:ℂ)^2 := by linear_combination -2 * e
  split <;> push_cast <;> conv_rhs => rw [u]
  all_goals module

theorem pauliTurn.entries (h : c^2+s^2 = 1) (i j k : Fin 3) :
    adMatrix (pauliTurn h i) j k + adMatrix (pauliTurn h i)⁻¹ j k =
      ((if i = k then 2 else 2-4*s^2 : ℝ):ℂ) * (if j = k then 1 else 0) := by
  rw [adMatrix,adMatrix,←Complex.ofReal_add,adjColor_eq_colorCoeff,adjColor_eq_colorCoeff,
    fund_inv,star_star,←colorCoeff_add,pauliTurn.symmetric h i k,colorCoeff_smul,colorCoeff_basis]
  split_ifs <;> simp

def colorDelta (v : SU2) := adMatrix v - (1 : Mat3)

theorem colorDelta.product (v : SU2) : (colorDelta v)ᴴ * colorDelta v =
    1+1 - (adMatrix v + adMatrix v⁻¹) := by
  have e : (adMatrix v)ᴴ * adMatrix v = 1 := adjoint_unitaryL v
  have t : adMatrix v⁻¹ = (adMatrix v)ᴴ := adjoint_inverse v
  rw [colorDelta,conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,e,
    Matrix.mul_one,Matrix.one_mul,t]
  abel

theorem colorDelta.symm (v : SU2) : (colorDelta v⁻¹)ᴴ * colorDelta v⁻¹ =
    (colorDelta v)ᴴ * colorDelta v := by
  rw [product,product,inv_inv,add_comm (adMatrix v⁻¹)]

theorem pauliTurn.square (h : c^2+s^2 = 1) :
    ∑ i : Fin 3, (colorDelta (pauliTurn h i))ᴴ * colorDelta (pauliTurn h i) =
      ((8*s^2 : ℝ):ℂ) • (1 : Mat3) := by
  ext j k
  simp only [Matrix.sum_apply,colorDelta.product,Matrix.add_apply,Matrix.sub_apply,
    pauliTurn.entries,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  by_cases e : j = k
  · subst j
    fin_cases k <;> simp (config := {decide := true}) [Fin.sum_univ_three] <;> ring
  simp [e]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.triple_color
#print axioms XuGap.MagneticGrid.Centered.pauliTurn.symmetric
#print axioms XuGap.MagneticGrid.Centered.pauliTurn.entries
#print axioms XuGap.MagneticGrid.Centered.colorDelta.product
#print axioms XuGap.MagneticGrid.Centered.colorDelta.symm
#print axioms XuGap.MagneticGrid.Centered.pauliTurn.square
