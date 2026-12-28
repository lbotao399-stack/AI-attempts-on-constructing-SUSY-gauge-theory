import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic

/-!
# Orientation of a complex matrix in paired frames

The real sign comes from 2 by 2 Schur elimination. A singular
paired pivot vanishes. Only this pivot is then varied before
taking a continuous limit of determinants.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Filter Topology
open scoped ComplexConjugate

abbrev Block := Matrix (Fin 2) (Fin 2) ℂ

def paired (A : Block) : Prop := A 1 0 = -conj (A 0 1) ∧ A 1 1 = conj (A 0 0)

theorem paired_mul {A B : Block} (ha : paired A) (hb : paired B) : paired (A*B) := by
  unfold paired
  simp only [Matrix.mul_apply,Fin.sum_univ_two,ha.1,ha.2,hb.1,hb.2,map_add,map_mul,
    map_neg,starRingEnd_self_apply]
  constructor <;> ring

theorem paired_sub {A B : Block} (ha : paired A) (hb : paired B) : paired (A-B) := by
  simp [paired,ha.1,ha.2,hb.1,hb.2,sub_eq_add_neg,add_comm]

theorem paired_scalar (t : ℝ) : paired ((t:ℂ) • (1:Block)) := by
  simp [paired]

theorem paired_value {A : Block} (h : paired A) :
    A.det = ((‖A 0 0‖^2 + ‖A 0 1‖^2:ℝ):ℂ) := by
  rw [Matrix.det_fin_two,h.1,h.2,mul_neg,sub_neg_eq_add,Complex.mul_conj,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Complex.ofReal_add]

theorem paired_sign {A : Block} (h : paired A) : A.det = (‖A.det‖:ℂ) := by
  rw [paired_value h,Complex.norm_of_nonneg (by positivity)]

theorem paired_null {A : Block} (h : paired A) (zero : A.det = 0) : A = 0 := by
  rw [paired_value h,Complex.ofReal_eq_zero] at zero
  have x : A 0 0 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖A 0 1‖])
  have y : A 0 1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖A 0 0‖])
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h.1,h.2,x,y]

theorem paired_inv {A : Block} (h : paired A) : paired A⁻¹ := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv,paired_value h,Matrix.adjugate_fin_two]
  simp [paired,h.1,h.2]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.paired_mul
#print axioms XuGap.MagneticGrid.paired_sub
#print axioms XuGap.MagneticGrid.paired_scalar
#print axioms XuGap.MagneticGrid.paired_value
#print axioms XuGap.MagneticGrid.paired_sign
#print axioms XuGap.MagneticGrid.paired_null
#print axioms XuGap.MagneticGrid.paired_inv
